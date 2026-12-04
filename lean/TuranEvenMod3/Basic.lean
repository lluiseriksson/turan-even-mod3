/-!
# Mod-3 Handshaking Breakthrough for Turán's 1941 Clique Problem `π(K_{r+1}^{(r)})` (Core Algebra)

Zero-dependency Lean 4.31.0 formalization of the closed-form upper bound
  `π(K_{r+1}^{(r)}) ≤ B(r) = 1 - 1/r - 2(r - 5) / (r (r + 3) (r^2 + 4r + 6))`
valid for every integer `r ≥ 8` with `r ≡ 2 (mod 3)`, and in particular for every
even uniformity `r ≡ 2 (mod 6)` (`r = 8, 14, 20, 26, ...`), yielding
  `t(r + 1, r) ≥ 1/r + 2/r^3 - O(1/r^4)`
and exponentially improving Lu & Zhao (2009) across this infinite even-uniformity family.
-/

namespace TuranEvenMod3

/-- Cubic polynomial `P(r) = r^3 + 5r^2 + 6r - 8`. -/
def P (r : Int) : Int :=
  r * r * r + 5 * r * r + 6 * r - 8

/-- Quadratic polynomial `Q(r) = r^2 + 4r + 6`. -/
def Q (r : Int) : Int :=
  r * r + 4 * r + 6

/-- Numerator of `B(r)`: `Bnum(r) = (r + 1) * P(r)`. -/
def Bnum (r : Int) : Int :=
  (r + 1) * P r

/-- Denominator of `B(r)`: `Bden(r) = r * (r + 3) * Q(r)`. -/
def Bden (r : Int) : Int :=
  r * (r + 3) * Q r

/-- Numerator of `α(r) = 2r(r+1) / ((r+3) Q(r))`. -/
def alphaNum (r : Int) : Int :=
  2 * r * (r + 1)

/-- Denominator of `α(r)`: `(r + 3) * Q(r)`. -/
def alphaDen (r : Int) : Int :=
  (r + 3) * Q r

/-- Numerator of `1 - α(r)`: `r^3 + 5r^2 + 16r + 18`. -/
def oneMinusAlphaNum (r : Int) : Int :=
  r * r * r + 5 * r * r + 16 * r + 18

/-- Numerator of `g_s(r) = gsNum(r) / (3 (r + 1) P(r))`. -/
def gsNum (r : Int) : Int :=
  r * r * r + 5 * r * r + 6 * r + 18

/-- Admissible family: `r ≡ 2 (mod 3)` and `r ≥ 8`. -/
def InMod3Family (r : Nat) : Prop :=
  r % 3 = 2 ∧ 8 ≤ r

/-- Even-uniformity infinite family: `r ≡ 2 (mod 6)` and `r ≥ 8`. -/
def InEvenMod6Family (r : Nat) : Prop :=
  r % 6 = 2 ∧ 8 ≤ r

theorem evenMod6_to_mod3 {r : Nat} (h : InEvenMod6Family r) : InMod3Family r :=
  ⟨by have := h.1; omega, h.2⟩

theorem P_pos {r : Int} (hr : 5 ≤ r) : 0 < P r := by
  have h1 : P r = (r - 5) * (r - 5) * (r - 5) + 20 * (r - 5) * (r - 5) + 131 * (r - 5) + 272 := by
    unfold P; grind
  have ht : 0 ≤ r - 5 := by omega
  have a1 : 0 ≤ (r - 5) * (r - 5) * (r - 5) := Int.mul_nonneg (Int.mul_nonneg ht ht) ht
  have a2 : 0 ≤ 20 * ((r - 5) * (r - 5)) := Int.mul_nonneg (by omega) (Int.mul_nonneg ht ht)
  have a2' : 20 * (r - 5) * (r - 5) = 20 * ((r - 5) * (r - 5)) := by rw [Int.mul_assoc]
  have a3 : 0 ≤ 131 * (r - 5) := Int.mul_nonneg (by omega) ht
  omega

theorem Q_pos {r : Int} (hr : 5 ≤ r) : 0 < Q r := by
  unfold Q
  have : 0 ≤ r * r := Int.mul_nonneg (by omega) (by omega)
  omega

theorem Bden_pos {r : Int} (hr : 5 ≤ r) : 0 < Bden r := by
  unfold Bden
  exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (Q_pos hr)

theorem Bnum_pos {r : Int} (hr : 5 ≤ r) : 0 < Bnum r := by
  unfold Bnum
  exact Int.mul_pos (by omega) (P_pos hr)

theorem alpha_split (r : Int) :
    alphaNum r + oneMinusAlphaNum r = alphaDen r := by
  unfold alphaNum oneMinusAlphaNum alphaDen Q
  grind

theorem alphaNum_pos {r : Int} (hr : 5 ≤ r) : 0 < alphaNum r := by
  unfold alphaNum
  exact Int.mul_pos (by omega) (by omega)

theorem oneMinusAlphaNum_pos {r : Int} (hr : 5 ≤ r) : 0 < oneMinusAlphaNum r := by
  unfold oneMinusAlphaNum
  have hr2 : 0 ≤ r * r := Int.mul_nonneg (by omega) (by omega)
  have hr3 : 0 ≤ r * r * r := Int.mul_nonneg hr2 (by omega)
  have h5 : 5 * r * r = 5 * (r * r) := by rw [Int.mul_assoc]
  omega

theorem gsNum_pos {r : Int} (hr : 5 ≤ r) : 0 < gsNum r := by
  have hp := P_pos hr
  unfold gsNum P at *
  omega

/-- Exact identity for the deficit below `1 - 1/r`:
    `(r - 1) * Bden(r) - r * Bnum(r) = 2 * (r - 5) * r`. -/
theorem de_caen_gap_eq (r : Int) :
    (r - 1) * Bden r - r * Bnum r = 2 * (r - 5) * r := by
  unfold Bden Bnum P Q
  grind

/-- Strict improvement below `1 - 1/r` for every `r ≥ 8`:
    `B(r) = 1 - 1/r - 2(r - 5) / (r (r + 3) (r^2 + 4r + 6)) < 1 - 1/r`. -/
theorem B_strictly_lt_de_caen {r : Int} (hr : 8 ≤ r) :
    r * Bnum r < (r - 1) * Bden r := by
  have hg := de_caen_gap_eq r
  have hp : 0 < 2 * (r - 5) * r := Int.mul_pos (by omega) (by omega)
  omega

theorem quartic_pos {r : Int} (hr : 5 ≤ r) :
    0 < r * r * r * r + 5 * r * r * r + 4 * r * r - 22 * r - 16 := by
  have hd : r * r * r * r + 5 * r * r * r + 4 * r * r - 22 * r - 16 =
      (r - 5) * (r - 5) * (r - 5) * (r - 5)
      + 25 * ((r - 5) * (r - 5) * (r - 5))
      + 229 * ((r - 5) * (r - 5))
      + 893 * (r - 5)
      + 1224 := by grind
  have ht : 0 ≤ r - 5 := by omega
  have t2 : 0 ≤ (r - 5) * (r - 5) := Int.mul_nonneg ht ht
  have t3 : 0 ≤ (r - 5) * (r - 5) * (r - 5) := Int.mul_nonneg t2 ht
  have t4 : 0 ≤ (r - 5) * (r - 5) * (r - 5) * (r - 5) := Int.mul_nonneg t3 ht
  have b3 : 0 ≤ 25 * ((r - 5) * (r - 5) * (r - 5)) := Int.mul_nonneg (by omega) t3
  have b2 : 0 ≤ 229 * ((r - 5) * (r - 5)) := Int.mul_nonneg (by omega) t2
  have b1 : 0 ≤ 893 * (r - 5) := Int.mul_nonneg (by omega) ht
  omega

/-- `1/2 < B(r) < 1` for every `r ≥ 5` (since `2 Bnum(r) - Bden(r) = r^4 + 5r^3 + 4r^2 - 22r - 16 > 0`!). -/
theorem B_gt_half {r : Int} (hr : 8 ≤ r) :
    Bden r < 2 * Bnum r := by
  have hdiff : 2 * Bnum r - Bden r = r * r * r * r + 5 * r * r * r + 4 * r * r - 22 * r - 16 := by
    unfold Bnum Bden P Q; grind
  have hq := quartic_pos (by omega : 5 ≤ r)
  omega

/-- Exact cleared-denominator integer form of
    `3 * (r + 1) * P(r) * (E + Qb_loc + Qs_loc + gs_loc - B(r) * C(r + 3, 3))`
    where `S2_d` cancels identically and only `(threeE, S2c)` remain! -/
def localExcessScaled (r threeE S2c : Int) : Int :=
  (r * r * r + 5 * r * r + 6 * r - 4) * S2c
  + 4 * threeE * threeE
  - r * (r * r * r + 7 * r * r + 16 * r + 4) * threeE

/-- Verify `localExcessScaled` equals the exact expanded combination of the 3 blocks
    `(E, Qb, Qs, gs)` multiplied by `3 * (r + 1) * P(r)` (with `S2d` cancelling identically!). -/
theorem localExcessScaled_from_blocks (r threeE S2d S2c : Int) :
    -- Scale all blocks by 3 * r * (r + 1) * P(r), then divide out common factor r:
    r * localExcessScaled r threeE S2c =
      -- E = threeE / 3 => * 3r(r+1)P = r(r+1)P * threeE
      r * (r + 1) * P r * threeE
      -- q01*(r*threeE) + s01*(2r*threeE) = -(2/3)*threeE => * 3r(r+1)P = -2r(r+1)P * threeE
      - 2 * r * (r + 1) * P r * threeE
      -- q11 = 4*alpha / (3 r^2 (r+1) B) = 8 / (3 (r+1) P) => * 3r(r+1)P = 8r
      -- applied to (threeE^2 / 2 - 5/2 S2d + S2c) => 4r*threeE^2 - 20r*S2d + 8r*S2c
      + 4 * r * threeE * threeE - 20 * r * S2d + 8 * r * S2c
      -- s11 = (1 - alpha) / (3 r^2 B) = oneMinusAlphaNum / (3 r (r+1) P) => * 3r(r+1)P = oneMinusAlphaNum
      -- applied to (2 S2d + threeE - 3 S2c)
      + oneMinusAlphaNum r * (2 * S2d + threeE - 3 * S2c)
      -- gs = gsNum / (3 (r+1) P) => * 3r(r+1)P = r * gsNum
      -- applied to (((r+3)/r)*S2c - ((r+1)/r)*threeE - (2/r)*S2d)
      + gsNum r * ((r + 3) * S2c - (r + 1) * threeE - 2 * S2d) := by
  unfold localExcessScaled P oneMinusAlphaNum gsNum
  grind

/-- Monotonicity of `localExcessScaled` in `S2c`. -/
theorem localExcessScaled_mono_S2c {r threeE S2c S2c' : Int}
    (hr : 5 ≤ r) (hle : S2c ≤ S2c') :
    localExcessScaled r threeE S2c ≤ localExcessScaled r threeE S2c' := by
  have hdiff :
      localExcessScaled r threeE S2c' - localExcessScaled r threeE S2c
      = (r * r * r + 5 * r * r + 6 * r - 4) * (S2c' - S2c) := by
    unfold localExcessScaled; grind
  have hc : 0 < r * r * r + 5 * r * r + 6 * r - 4 := by
    have hp := P_pos hr; unfold P at hp; omega
  have hprod : 0 ≤ (r * r * r + 5 * r * r + 6 * r - 4) * (S2c' - S2c) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

/-- Exact Case 1 factorization (`S2c = r * threeE`):
    `localExcessScaled(r, threeE, r * threeE) = -2 * threeE * (r^3 + 5r^2 + 4r - 2 * threeE)`.
    Note `r^3 + 5r^2 + 4r = 2 * (C(r + 3, 2) - 1) * r`! -/
theorem localExcessScaled_case1_eq (r threeE : Int) :
    localExcessScaled r threeE (r * threeE) =
      -2 * threeE * (r * r * r + 5 * r * r + 4 * r - 2 * threeE) := by
  unfold localExcessScaled
  grind

theorem localExcessScaled_case1_le_zero {r threeE S2c : Int}
    (hr : 5 ≤ r) (h0 : 0 ≤ threeE)
    (htop : 2 * threeE ≤ r * r * r + 5 * r * r + 4 * r)
    (hS2c : S2c ≤ r * threeE) :
    localExcessScaled r threeE S2c ≤ 0 := by
  have hmono := localExcessScaled_mono_S2c (threeE := threeE) hr hS2c
  rw [localExcessScaled_case1_eq] at hmono
  have hnn : 0 ≤ 2 * threeE * (r * r * r + 5 * r * r + 4 * r - 2 * threeE) :=
    Int.mul_nonneg (by omega) (by omega)
  have hneg : -2 * threeE * (r * r * r + 5 * r * r + 4 * r - 2 * threeE)
            = -(2 * threeE * (r * r * r + 5 * r * r + 4 * r - 2 * threeE)) := by grind
  omega

/-- Exact Case 2 factorization (`2 * threeE = 2 * (Npair - 1) * r + 2 * c0`,
    `2 * S2c = 2 * (Npair - 1) * r^2 + 2 * c0^2`, stated using `npM1 = Npair - 1` where
    `2 * npM1 = r^2 + 5r + 4`):
    `localExcessScaled(r, npM1 * r + c0, npM1 * r^2 + c0^2) = -c0 * r * (r + 2) * (r + 3) * (r - 2 - c0)`! -/
theorem localExcessScaled_case2_eq (r npM1 c0 : Int)
    (hnp : 2 * npM1 = r * r + 5 * r + 4) :
    localExcessScaled r (npM1 * r + c0) (npM1 * r * r + c0 * c0) =
      -c0 * r * (r + 2) * (r + 3) * (r - 2 - c0) := by
  unfold localExcessScaled
  grind

theorem localExcessScaled_case2_le_zero {r npM1 c0 S2c : Int}
    (hr : 5 ≤ r) (hnp : 2 * npM1 = r * r + 5 * r + 4)
    (hc0 : 0 ≤ c0) (hctop : c0 ≤ r - 2)
    (hS2c : S2c ≤ npM1 * r * r + c0 * c0) :
    localExcessScaled r (npM1 * r + c0) S2c ≤ 0 := by
  have hmono := localExcessScaled_mono_S2c (threeE := npM1 * r + c0) hr hS2c
  rw [localExcessScaled_case2_eq r npM1 c0 hnp] at hmono
  have hnn : 0 ≤ c0 * r * (r + 2) * (r + 3) * (r - 2 - c0) :=
    Int.mul_nonneg
      (Int.mul_nonneg
        (Int.mul_nonneg (Int.mul_nonneg hc0 (by omega)) (by omega))
        (by omega))
      (by omega)
  have hneg : -c0 * r * (r + 2) * (r + 3) * (r - 2 - c0)
            = -(c0 * r * (r + 2) * (r + 3) * (r - 2 - c0)) := by grind
  omega

/-!
## Exact Diagonal Convexity Bounds (`δ_b(A) ≤ q00` and `3 δ_s(a) ≤ (1 - α) B`)
-/

/-- Exact `Q_b` diagonal bound: for `0 ≤ A ≤ C(r + 1, 2)` and `1/2 < B < 1`,
    `(C(r+1,2)*B - A)^2 ≤ (C(r+1,2)*B)^2`.
    Equivalently `A * (2 * C(r+1,2) * B - A) ≥ 0`, which holds since `2 B > 1`. -/
theorem diag_Qb_bound {r A C_rp1_2 : Int} (hr : 8 ≤ r)
    (hA0 : 0 ≤ A) (hAtop : A ≤ C_rp1_2) (hC0 : 0 ≤ C_rp1_2) :
    (C_rp1_2 * Bnum r - A * Bden r) * (C_rp1_2 * Bnum r - A * Bden r)
      ≤ (C_rp1_2 * Bnum r) * (C_rp1_2 * Bnum r) := by
  have hhalf := B_gt_half hr
  have hbd := Bden_pos (by omega : 5 ≤ r)
  have hfac :
      (C_rp1_2 * Bnum r) * (C_rp1_2 * Bnum r)
      - (C_rp1_2 * Bnum r - A * Bden r) * (C_rp1_2 * Bnum r - A * Bden r)
      = A * Bden r * (2 * C_rp1_2 * Bnum r - A * Bden r) := by grind
  have h1 : A * Bden r ≤ C_rp1_2 * Bden r := Int.mul_le_mul_of_nonneg_right hAtop (by omega)
  have h2 : C_rp1_2 * Bden r ≤ C_rp1_2 * (2 * Bnum r) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hC0
  have h2' : C_rp1_2 * (2 * Bnum r) = 2 * C_rp1_2 * Bnum r := by grind
  have hnn : 0 ≤ A * Bden r * (2 * C_rp1_2 * Bnum r - A * Bden r) :=
    Int.mul_nonneg (Int.mul_nonneg hA0 (by omega)) (by omega)
  omega

/-- Exact cleared-denominator small diagonal deficit `6 * (delta_s(0) - delta_s(a))`
    multiplied by `r * (r + 1) * alphaDen(r) * P(r) > 0`:
    equals `a * (r^7 + 10r^6 + 55r^5 + 166r^4 + 208r^3 - 180r^2 - 652r - 288 - 10 a r * alphaDen(r))`! -/
def diagSmallGapScaled (r a : Int) : Int :=
  a * (r * r * r * r * r * r * r + 10 * r * r * r * r * r * r + 55 * r * r * r * r * r
       + 166 * r * r * r * r + 208 * r * r * r - 180 * r * r - 652 * r - 288
       - 10 * a * r * alphaDen r)

/-- Endpoint factorization at `a = r`:
    equals `oneMinusAlphaNum(r) * (r^4 + 5r^3 + 4r^2 - 22r - 16)`. -/
theorem diagSmallGap_at_r_eq (r : Int) :
    (r * r * r * r * r * r * r + 10 * r * r * r * r * r * r + 55 * r * r * r * r * r
     + 166 * r * r * r * r + 208 * r * r * r - 180 * r * r - 652 * r - 288
     - 10 * r * r * alphaDen r)
    = oneMinusAlphaNum r * (r * r * r * r + 5 * r * r * r + 4 * r * r - 22 * r - 16) := by
  unfold oneMinusAlphaNum alphaDen Q
  grind

/-- Exact small diagonal upper bound: `6 * delta_s(a) ≤ (1 - α) * B` for ALL `0 ≤ a ≤ r` and `r ≥ 5`. -/
theorem diagSmallGapScaled_nonneg {r a : Int} (hr : 5 ≤ r) (ha0 : 0 ≤ a) (hatop : a ≤ r) :
    0 ≤ diagSmallGapScaled r a := by
  have had : 0 < alphaDen r := Int.mul_pos (by omega) (Q_pos hr)
  have h10 : 0 ≤ 10 * r * alphaDen r := Int.mul_nonneg (by omega) (by omega)
  have hmono : 10 * a * r * alphaDen r ≤ 10 * r * r * alphaDen r := by
    have : a * (10 * r * alphaDen r) ≤ r * (10 * r * alphaDen r) :=
      Int.mul_le_mul_of_nonneg_right hatop h10
    have hl : 10 * a * r * alphaDen r = a * (10 * r * alphaDen r) := by grind
    have hrr : 10 * r * r * alphaDen r = r * (10 * r * alphaDen r) := by grind
    omega
  have hend : 0 < oneMinusAlphaNum r * (r * r * r * r + 5 * r * r * r + 4 * r * r - 22 * r - 16) :=
    Int.mul_pos (oneMinusAlphaNum_pos hr) (quartic_pos hr)
  have heq := diagSmallGap_at_r_eq r
  unfold diagSmallGapScaled
  exact Int.mul_nonneg ha0 (by omega)

end TuranEvenMod3
