import TuranEvenMod3.Basic

/-!
# Codegree-Vector Mod-3 Obstruction and Local Master Theorem

Zero-dependency Lean 4.31.0 formalization of:
1. Finite summation `finSum : (Fin m → Int) → Int` and the elementary Cauchy/nonnegativity
   lemma `∑ x_i^2 ≤ (∑ x_i)^2` for non-negative integer vectors (`finSum_sq_le_sq_finSum`).
2. Mod-3 arithmetic lemma (`npair_mul_r_mod3`): for every `r ≡ 2 (mod 3)`,
   `C(r + 3, 2) * r ≡ 2 (mod 3)`.
3. Mod-3 Obstruction (`mod3_handshaking_obstruction`): for any codegree vector
   `c : Fin (npair r) → Int` satisfying `∀ p, c p ≤ r` and divisibility by 3
   (`∃ E, finSum c = 3 * E`, supplied by the 3-uniform Handshaking Lemma proved in Section 2),
   `finSum c ≤ C(r + 3, 2) * r - 2`.
4. Elementary Case-1 and Case-2 `∑ (c p)^2` bounds (`sumCodegSq_case1`, `sumCodegSq_case2`).
5. End-to-end local master theorem (`local_master_3graph_ineq`) on any finite codegree vector
   `c : Fin (npair r) → Int` with `0 ≤ c p ≤ r` and `3 ∣ ∑ c p`.
-/

namespace TuranEvenMod3

/-- Finite sum `∑_{i : Fin m} f i`. -/
def finSum : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => finSum (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

theorem finSum_zero (m : Nat) : finSum (fun _ : Fin m => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [finSum, ih]

theorem finSum_const (m : Nat) (c : Int) : finSum (fun _ : Fin m => c) = (m : Int) * c := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => simp [finSum, ih]; grind

theorem finSum_add {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => simp only [finSum]; rw [ih _ _]; omega

theorem finSum_sub {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => simp only [finSum]; rw [ih _ _]; omega

theorem finSum_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => simp only [finSum]; rw [ih _, Int.mul_add]

theorem finSum_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum]; rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

theorem finSum_nonneg {m : Nat} {f : Fin m → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem finSum_le {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

/-- One-line Book lemma: for non-negative integers `x : Fin m → Int`,
    `∑_i (x i)^2 ≤ (∑_i x i)^2`. -/
theorem finSum_sq_le_sq_finSum {m : Nat} {x : Fin m → Int} (hx : ∀ i, 0 ≤ x i) :
    finSum (fun i => x i * x i) ≤ finSum x * finSum x := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    have hx' : ∀ i : Fin m, 0 ≤ x i.castSucc := fun i => hx i.castSucc
    have hih := ih hx'
    have hsum_nn : 0 ≤ finSum (fun i : Fin m => x i.castSucc) := finSum_nonneg hx'
    have hlast_nn : 0 ≤ x ⟨m, Nat.lt_succ_self m⟩ := hx ⟨m, Nat.lt_succ_self m⟩
    have hcross : 0 ≤ 2 * finSum (fun i : Fin m => x i.castSucc) * x ⟨m, Nat.lt_succ_self m⟩ :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hsum_nn) hlast_nn
    have hexp :
        (finSum (fun i : Fin m => x i.castSucc) + x ⟨m, Nat.lt_succ_self m⟩) *
        (finSum (fun i : Fin m => x i.castSucc) + x ⟨m, Nat.lt_succ_self m⟩) =
        finSum (fun i : Fin m => x i.castSucc) * finSum (fun i : Fin m => x i.castSucc)
        + 2 * finSum (fun i : Fin m => x i.castSucc) * x ⟨m, Nat.lt_succ_self m⟩
        + x ⟨m, Nat.lt_succ_self m⟩ * x ⟨m, Nat.lt_succ_self m⟩ := by grind
    omega

/-- Number of unordered pairs `C(r + 3, 2) = (r + 3) * (r + 2) / 2`. -/
def npair (r : Nat) : Nat := (r + 3) * (r + 2) / 2

theorem two_mul_npair (r : Nat) : 2 * (npair r : Int) = ((r : Int) + 3) * ((r : Int) + 2) := by
  have heven : 2 * ((r + 3) * (r + 2) / 2) = (r + 3) * (r + 2) := by
    have hdiv : 2 ∣ (r + 3) * (r + 2) := by
      have : r % 2 = 0 ∨ r % 2 = 1 := by omega
      rcases this with h | h
      · refine ⟨(r + 3) * (r / 2 + 1), ?_⟩
        have hr : r = 2 * (r / 2) := by omega
        grind
      · refine ⟨(r / 2 + 2) * (r + 2), ?_⟩
        have hr : r = 2 * (r / 2) + 1 := by omega
        grind
    rcases hdiv with ⟨q, hq⟩
    rw [hq]
    omega
  unfold npair
  have hcast : (2 * ((r + 3) * (r + 2) / 2) : Nat) = ((r + 3) * (r + 2) : Nat) := heven
  have hcastI : (2 : Int) * (((r + 3) * (r + 2) / 2 : Nat) : Int) = (((r + 3) * (r + 2) : Nat) : Int) := by
    exact_mod_cast hcast
  push_cast at hcastI
  exact hcastI

/-- **Mod-3 Arithmetic Lemma:** for every `r ≡ 2 (mod 3)`, `C(r + 3, 2) * r ≡ 2 (mod 3)`! -/
theorem npair_mul_r_mod3 {r : Nat} (hmod : r % 3 = 2) :
    ((npair r : Int) * (r : Int)) % 3 = 2 := by
  have h2 := two_mul_npair r
  let q : Int := (r / 3 : Nat)
  have hr : (r : Int) = 3 * q + 2 := by dsimp [q]; omega
  have hmul : 2 * ((npair r : Int) * (r : Int))
      = 3 * (9 * q * q * q + 33 * q * q + 38 * q + 13) + 1 := by
    have : 2 * ((npair r : Int) * (r : Int)) = ((r : Int) + 3) * ((r : Int) + 2) * (r : Int) := by
      grind
    rw [this, hr]
    grind
  omega

/-- **Mod-3 Handshaking Obstruction:** if `r ≡ 2 (mod 3)` and a pair-codegree vector
    `c : Fin (npair r) → Int` satisfies `∀ p, 0 ≤ c p ≤ r` and `3 ∣ ∑ c p` (since `∑ c_p = 3|E(G)|`),
    then `∑ c_p ≤ C(r + 3, 2) * r - 2`! -/
theorem mod3_handshaking_obstruction {r : Nat} (hmod : r % 3 = 2)
    (c : Fin (npair r) → Int) (hmax : ∀ p, c p ≤ (r : Int))
    (hdiv3 : ∃ E : Int, finSum c = 3 * E) :
    finSum c ≤ (npair r : Int) * (r : Int) - 2 := by
  have hle : finSum c ≤ (npair r : Int) * (r : Int) := by
    have := finSum_le (f := c) (g := fun _ => (r : Int)) hmax
    rwa [finSum_const] at this
  rcases hdiv3 with ⟨E, hE⟩
  have hm3 := npair_mul_r_mod3 hmod
  omega

/-- Case 1 codegree-square bound: `∀ p, 0 ≤ c p ≤ r → ∑ (c p)^2 ≤ r * ∑ c p`. -/
theorem sumCodegSq_case1 {m : Nat} (c : Fin m → Int) (D : Int)
    (h0 : ∀ p, 0 ≤ c p) (hmax : ∀ p, c p ≤ D) :
    finSum (fun p => c p * c p) ≤ D * finSum c := by
  rw [← finSum_mul_left]
  apply finSum_le
  intro p
  have h1 := h0 p
  have h2 := hmax p
  have : 0 ≤ (D - c p) * c p := Int.mul_nonneg (by omega) h1
  grind

/-- Case 2 codegree-square bound (one-line Book proof via `x_p = D - c p ≥ 0`):
    if `∑ c p = (m - 1) * D + c0` and `∀ p, c p ≤ D`, then
    `∑ (c p)^2 ≤ (m - 1) * D^2 + c0^2`. -/
theorem sumCodegSq_case2 {m : Nat} (c : Fin m → Int) (D c0 : Int)
    (hmax : ∀ p, c p ≤ D) (hsum : finSum c = ((m : Int) - 1) * D + c0) :
    finSum (fun p => c p * c p) ≤ ((m : Int) - 1) * D * D + c0 * c0 := by
  let x : Fin m → Int := fun p => D - c p
  have hx : ∀ p, 0 ≤ x p := fun p => by dsimp [x]; have := hmax p; omega
  have hsum_x : finSum x = D - c0 := by
    dsimp [x]
    rw [finSum_sub, finSum_const, hsum]
    grind
  have hsq_x : finSum (fun p => x p * x p) = (m : Int) * D * D - 2 * D * finSum c + finSum (fun p => c p * c p) := by
    have hpt : ∀ p, x p * x p = D * D - 2 * D * c p + c p * c p := fun p => by dsimp [x]; grind
    rw [finSum_congr hpt, finSum_add, finSum_sub, finSum_const, finSum_mul_left]
    grind
  have hineq := finSum_sq_le_sq_finSum hx
  rw [hsq_x, hsum_x, hsum] at hineq
  have halg :
      (m : Int) * D * D - 2 * D * (((m : Int) - 1) * D + c0) + finSum (fun p => c p * c p) ≤ (D - c0) * (D - c0)
      → finSum (fun p => c p * c p) ≤ ((m : Int) - 1) * D * D + c0 * c0 := by grind
  exact halg hineq

/-- **END-TO-END LOCAL MASTER 3-GRAPH THEOREM:**
    For EVERY `r ≥ 8` with `r ≡ 2 (mod 3)`, and EVERY pair-codegree vector `c : Fin (npair r) → Int`
    of a 3-graph `G` on `r + 3` vertices (so `∀ p, 0 ≤ c p ≤ r` and `3 ∣ ∑ c p`),
    `localExcessScaled(r, ∑ c p, ∑ (c p)^2) ≤ 0`. -/
theorem local_master_3graph_ineq {r : Nat} (hfam : InMod3Family r)
    (c : Fin (npair r) → Int)
    (h0 : ∀ p, 0 ≤ c p) (hmax : ∀ p, c p ≤ (r : Int))
    (hdiv3 : ∃ E : Int, finSum c = 3 * E) :
    localExcessScaled (r : Int) (finSum c) (finSum (fun p => c p * c p)) ≤ 0 := by
  rcases hfam with ⟨hmod, hr8⟩
  have hsum_nn : 0 ≤ finSum c := finSum_nonneg h0
  have hobs := mod3_handshaking_obstruction hmod c hmax hdiv3
  have h2np := two_mul_npair r
  let npM1 : Int := (npair r : Int) - 1
  have hnpM1 : 2 * npM1 = (r : Int) * (r : Int) + 5 * (r : Int) + 4 := by
    dsimp [npM1]; grind
  by_cases hcase : finSum c ≤ npM1 * (r : Int)
  · have h2top : 2 * finSum c ≤ (r : Int) * (r : Int) * (r : Int) + 5 * (r : Int) * (r : Int) + 4 * (r : Int) := by
      have : 2 * finSum c ≤ 2 * (npM1 * (r : Int)) := by omega
      have hmul : 2 * (npM1 * (r : Int)) = (2 * npM1) * (r : Int) := by grind
      rw [hmul, hnpM1] at this
      grind
    have hS2c := sumCodegSq_case1 c (r : Int) h0 hmax
    exact localExcessScaled_case1_le_zero (by omega) hsum_nn h2top hS2c
  · let c0 : Int := finSum c - npM1 * (r : Int)
    have hc0_nn : 0 ≤ c0 := by dsimp [c0]; omega
    have hc0_top : c0 ≤ (r : Int) - 2 := by
      dsimp [c0, npM1] at *
      have : (npair r : Int) * (r : Int) - 2 - ((npair r : Int) - 1) * (r : Int) = (r : Int) - 2 := by
        grind
      omega
    have hsum_eq : finSum c = npM1 * (r : Int) + c0 := by dsimp [c0]; omega
    have hS2c := sumCodegSq_case2 c (r : Int) c0 hmax hsum_eq
    rw [hsum_eq]
    exact localExcessScaled_case2_le_zero (by omega) hnpM1 hc0_nn hc0_top hS2c

end TuranEvenMod3
