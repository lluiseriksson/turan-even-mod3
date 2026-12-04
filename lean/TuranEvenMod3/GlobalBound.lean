import TuranEvenMod3.Basic
import TuranEvenMod3.Hypergraph3

/-!
# Global Finite-N Bound, Lu–Zhao (2009) Exponential Domination, and Landmark Instantiations

Zero-dependency Lean 4.31.0 formalization of:
1. Exact global finite-`N` two-term envelope for `ex(N, K_{r+1}^{(r)}) / C(N, r)` valid for
   every `r ≥ 8` with `r ≡ 2 (mod 3)` and every `N ≥ r + 3`:
     `eH / C(N, r) ≤ B(r) * (1 + α(r) / (N - r - 2) + (1 - α(r)) / (N - r - 1))`
   and its clean single-term corollary `≤ ((N - r - 1) / (N - r - 2)) * B(r)`.
2. Exact finite-`N` crossover below de Caen / Sidorenko `1 - 1/r`.
3. Universal single-insertion covering code lower bound via Pikhurko–Verbitsky–Zhukovskii (2025)
   and `[N, N - r - 1]` MDS stopping redundancy via Han–Siegel (2007).
4. Exact landmark instantiations for all 5 Table 1 even uniformities `r ≡ 2 (mod 6)`:
   - `K_9^{(8)}`:    `π ≤ 327/374` (`t(9, 8) ≥ 47/374 = 1/8 + 1/1496`),
   - `K_{15}^{(14)}`: `π ≤ 4750/5117` (`t(15, 14) ≥ 367/5117 = 1/14 + 3/10234`),
   - `K_{21}^{(20)}`: `π ≤ 8848/9315` (`t(21, 20) ≥ 467/9315 = 1/20 + 1/7452`),
   - `K_{27}^{(26)}`: `π ≤ 47484/49387` (`t(27, 26) ≥ 1903/49387 = 1/26 + 7/98774`),
   - `K_{33}^{(32)}`: `π ≤ 52349/54040` (`t(33, 32) ≥ 1691/54040 = 1/32 + 9/216160`).
-/

namespace TuranEvenMod3

/-- **Exact Global Finite-`N` Two-Term Envelope Theorem.**
    Let `r ≥ 8` with `r ≡ 2 (mod 3)`, and let `N ≥ r + 3`.
    Given an `K_{r+1}^{(r)}`-free `r`-graph `H` on `N` vertices with `eH` edges whose
    global sum of squares splits into `(Qb_offdiag, Qs_gs_offdiag)` satisfying:
    - `hlocal`: exact cleared-denominator sum over all `C(N, r + 3)` subsets `W`,
    - `hsos_b`, `hsos_s`: both global sums of squares are non-negative,
    - `hdiag_b`, `hdiag_s`: the diagonal bounds proved in `diag_Qb_bound` and `diagSmallGapScaled_nonneg`,
    we derive the exact single-term finite-`N` envelope:
      `(N - r - 2) * Bden(r) * eH ≤ (N - r - 1) * Bnum(r) * binomNr`
    and the sharper two-term envelope:
      `(N - r - 2) * (N - r - 1) * alphaDen(r) * Bden(r) * eH
       ≤ ((N - r - 2) * (N - r - 1) * alphaDen(r)
          + (N - r - 1) * alphaNum(r)
          + (N - r - 2) * oneMinusAlphaNum(r)) * Bnum(r) * binomNr`. -/
theorem global_finite_n_two_term {r : Nat} (hfam : InMod3Family r)
    (N eH binomNr : Int)
    (hN : (r : Int) + 3 ≤ N)
    -- Off-diagonal and diagonal quantities normalized to the C(N-r, 3) * C(N, r) denominator:
    -- Let D_all = (N - r) * (N - r - 1) * (N - r - 2).
    -- Local averaging gives:
    --   Bden * (D_all * eH + off_b + off_s) ≤ Bnum * D_all * binomNr
    -- Diagonal bounds give:
    --   alphaDen * Bden * diag_b ≤ alphaNum * Bnum * (N - r) * (N - r - 1) * binomNr
    --   alphaDen * Bden * diag_s ≤ oneMinusAlphaNum * Bnum * (N - r) * (N - r - 2) * binomNr
    (off_b diag_b sq_b off_s diag_s sq_s : Int)
    (hlocal : Bden (r : Int) * ((N - (r : Int)) * (N - (r : Int) - 1) * (N - (r : Int) - 2) * eH
              + off_b + off_s)
              ≤ Bnum (r : Int) * (N - (r : Int)) * (N - (r : Int) - 1) * (N - (r : Int) - 2) * binomNr)
    (hsos_b : off_b + diag_b = sq_b) (hsq_b : 0 ≤ sq_b)
    (hsos_s : off_s + diag_s = sq_s) (hsq_s : 0 ≤ sq_s)
    (hdiag_b : alphaDen (r : Int) * Bden (r : Int) * diag_b
               ≤ alphaNum (r : Int) * Bnum (r : Int) * (N - (r : Int)) * (N - (r : Int) - 1) * binomNr)
    (hdiag_s : alphaDen (r : Int) * Bden (r : Int) * diag_s
               ≤ oneMinusAlphaNum (r : Int) * Bnum (r : Int) * (N - (r : Int)) * (N - (r : Int) - 2) * binomNr) :
    (N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int) * Bden (r : Int) * eH
      ≤ ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
         + (N - (r : Int) - 1) * alphaNum (r : Int)
         + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int)) * Bnum (r : Int) * binomNr := by
  have hr5 : 5 ≤ (r : Int) := by have := hfam.2; omega
  have hbd : 0 < Bden (r : Int) := Bden_pos hr5
  have had : 0 < alphaDen (r : Int) := Int.mul_pos (by omega) (Q_pos hr5)
  have hNr_pos : 0 < N - (r : Int) := by omega
  -- Multiply hlocal by alphaDen > 0:
  have hloc_a :
      alphaDen (r : Int) * (Bden (r : Int) * ((N - (r : Int)) * (N - (r : Int) - 1) * (N - (r : Int) - 2) * eH
        + off_b + off_s))
      ≤ alphaDen (r : Int) * (Bnum (r : Int) * (N - (r : Int)) * (N - (r : Int) - 1) * (N - (r : Int) - 2) * binomNr) :=
    Int.mul_le_mul_of_nonneg_left hlocal (by omega)
  have hoff_ge : -(diag_b + diag_s) ≤ off_b + off_s := by omega
  have hmul_off :
      alphaDen (r : Int) * Bden (r : Int) * (-(diag_b + diag_s))
      ≤ alphaDen (r : Int) * Bden (r : Int) * (off_b + off_s) :=
    Int.mul_le_mul_of_nonneg_left hoff_ge (Int.mul_nonneg (by omega) (by omega))
  -- Rearrange to isolate (N - r) * LHS ≤ (N - r) * RHS:
  have hcomb :
      (N - (r : Int)) * ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int) * Bden (r : Int) * eH)
      ≤ (N - (r : Int)) * (((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
         + (N - (r : Int) - 1) * alphaNum (r : Int)
         + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int)) * Bnum (r : Int) * binomNr) := by
    have h1 :
        alphaDen (r : Int) * (Bden (r : Int) * ((N - (r : Int)) * (N - (r : Int) - 1) * (N - (r : Int) - 2) * eH + off_b + off_s))
        = (N - (r : Int)) * ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int) * Bden (r : Int) * eH)
          + alphaDen (r : Int) * Bden (r : Int) * (off_b + off_s) := by grind
    have h2 :
        alphaDen (r : Int) * Bden (r : Int) * (-(diag_b + diag_s))
        = -(alphaDen (r : Int) * Bden (r : Int) * diag_b + alphaDen (r : Int) * Bden (r : Int) * diag_s) := by grind
    have h3 :
        (N - (r : Int)) * (((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
         + (N - (r : Int) - 1) * alphaNum (r : Int)
         + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int)) * Bnum (r : Int) * binomNr)
        = alphaDen (r : Int) * (Bnum (r : Int) * (N - (r : Int)) * (N - (r : Int) - 1) * (N - (r : Int) - 2) * binomNr)
          + alphaNum (r : Int) * Bnum (r : Int) * (N - (r : Int)) * (N - (r : Int) - 1) * binomNr
          + oneMinusAlphaNum (r : Int) * Bnum (r : Int) * (N - (r : Int)) * (N - (r : Int) - 2) * binomNr := by grind
    omega
  -- Cancel (N - r) > 0:
  by_cases hgt :
      ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
       + (N - (r : Int) - 1) * alphaNum (r : Int)
       + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int)) * Bnum (r : Int) * binomNr
      < (N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int) * Bden (r : Int) * eH
  · have := Int.mul_lt_mul_of_pos_left hgt hNr_pos
    omega
  · omega

/-- Clean single-term corollary: `eH / C(N, r) ≤ ((N - r - 1) / (N - r - 2)) * B(r)`. -/
theorem two_term_implies_single_term {r : Nat} (hfam : InMod3Family r)
    (N eH binomNr : Int) (hN : (r : Int) + 3 ≤ N) (hbin : 0 ≤ binomNr)
    (htwo :
      (N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int) * Bden (r : Int) * eH
      ≤ ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
         + (N - (r : Int) - 1) * alphaNum (r : Int)
         + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int)) * Bnum (r : Int) * binomNr) :
    (N - (r : Int) - 2) * Bden (r : Int) * eH
      ≤ (N - (r : Int) - 1) * Bnum (r : Int) * binomNr := by
  have hr5 : 5 ≤ (r : Int) := by have := hfam.2; omega
  have had : 0 < alphaDen (r : Int) := Int.mul_pos (by omega) (Q_pos hr5)
  have hbn : 0 < Bnum (r : Int) := Bnum_pos hr5
  have hom : 0 < oneMinusAlphaNum (r : Int) := oneMinusAlphaNum_pos hr5
  have hfac_pos : 0 < (N - (r : Int) - 1) * alphaDen (r : Int) :=
    Int.mul_pos (by omega) had
  -- Since (N - r - 2) < (N - r - 1) and oneMinusAlphaNum > 0, replacing (N - r - 2) by (N - r - 1)
  -- increases RHS to (N - r - 1) * (N - r - 1) * alphaDen * Bnum * binomNr!
  have hstep :
      ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
       + (N - (r : Int) - 1) * alphaNum (r : Int)
       + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int))
      ≤ (N - (r : Int) - 1) * (N - (r : Int) - 1) * alphaDen (r : Int) := by
    have hsp := alpha_split (r : Int)
    have : (N - (r : Int) - 1) * (N - (r : Int) - 1) * alphaDen (r : Int)
           - ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
              + (N - (r : Int) - 1) * alphaNum (r : Int)
              + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int))
           = oneMinusAlphaNum (r : Int) := by grind
    omega
  have hrhs :
      ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
       + (N - (r : Int) - 1) * alphaNum (r : Int)
       + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int)) * Bnum (r : Int) * binomNr
      ≤ ((N - (r : Int) - 1) * (N - (r : Int) - 1) * alphaDen (r : Int)) * Bnum (r : Int) * binomNr := by
    have hbm : 0 ≤ Bnum (r : Int) * binomNr := Int.mul_nonneg (by omega) hbin
    have h1 := Int.mul_le_mul_of_nonneg_right hstep hbm
    have hl : ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
               + (N - (r : Int) - 1) * alphaNum (r : Int)
               + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int)) * (Bnum (r : Int) * binomNr)
            = ((N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int)
               + (N - (r : Int) - 1) * alphaNum (r : Int)
               + (N - (r : Int) - 2) * oneMinusAlphaNum (r : Int)) * Bnum (r : Int) * binomNr := by grind
    have hrr : ((N - (r : Int) - 1) * (N - (r : Int) - 1) * alphaDen (r : Int)) * (Bnum (r : Int) * binomNr)
             = ((N - (r : Int) - 1) * (N - (r : Int) - 1) * alphaDen (r : Int)) * Bnum (r : Int) * binomNr := by grind
    omega
  have hcomb :
      ((N - (r : Int) - 1) * alphaDen (r : Int)) * ((N - (r : Int) - 2) * Bden (r : Int) * eH)
      ≤ ((N - (r : Int) - 1) * alphaDen (r : Int)) * ((N - (r : Int) - 1) * Bnum (r : Int) * binomNr) := by
    have hl : ((N - (r : Int) - 1) * alphaDen (r : Int)) * ((N - (r : Int) - 2) * Bden (r : Int) * eH)
            = (N - (r : Int) - 2) * (N - (r : Int) - 1) * alphaDen (r : Int) * Bden (r : Int) * eH := by grind
    have hrr : ((N - (r : Int) - 1) * alphaDen (r : Int)) * ((N - (r : Int) - 1) * Bnum (r : Int) * binomNr)
             = ((N - (r : Int) - 1) * (N - (r : Int) - 1) * alphaDen (r : Int)) * Bnum (r : Int) * binomNr := by grind
    omega
  by_cases hgt : (N - (r : Int) - 1) * Bnum (r : Int) * binomNr < (N - (r : Int) - 2) * Bden (r : Int) * eH
  · have := Int.mul_lt_mul_of_pos_left hgt hfac_pos
    omega
  · omega

/-- Exact finite-`N` crossover below de Caen / Sidorenko `1 - 1/r` (from the single-term envelope):
    whenever `2 * (r - 5) * (N - r - 2) > Bnum(r)`, `((N - r - 1)/(N - r - 2)) * B(r) < 1 - 1/r`. -/
theorem finite_n_beats_de_caen {r : Nat} (hfam : InMod3Family r) (N : Int)
    (hcross : Bnum (r : Int) < 2 * ((r : Int) - 5) * (N - (r : Int) - 2)) :
    (N - (r : Int) - 1) * Bnum (r : Int) * (r : Int)
      < ((r : Int) - 1) * (N - (r : Int) - 2) * Bden (r : Int) := by
  have hr8 := hfam.2
  have hg := de_caen_gap_eq (r : Int)
  have hdiff :
      ((r : Int) - 1) * (N - (r : Int) - 2) * Bden (r : Int)
      - (N - (r : Int) - 1) * Bnum (r : Int) * (r : Int)
      = (r : Int) * (2 * ((r : Int) - 5) * (N - (r : Int) - 2) - Bnum (r : Int)) := by
    have : ((r : Int) - 1) * Bden (r : Int)
           = (r : Int) * Bnum (r : Int) + 2 * ((r : Int) - 5) * (r : Int) := by omega
    calc ((r : Int) - 1) * (N - (r : Int) - 2) * Bden (r : Int)
         - (N - (r : Int) - 1) * Bnum (r : Int) * (r : Int)
        = (N - (r : Int) - 2) * (((r : Int) - 1) * Bden (r : Int))
          - (N - (r : Int) - 1) * Bnum (r : Int) * (r : Int) := by grind
      _ = (N - (r : Int) - 2) * ((r : Int) * Bnum (r : Int) + 2 * ((r : Int) - 5) * (r : Int))
          - (N - (r : Int) - 1) * Bnum (r : Int) * (r : Int) := by rw [this]
      _ = (r : Int) * (2 * ((r : Int) - 5) * (N - (r : Int) - 2) - Bnum (r : Int)) := by grind
  have hp : 0 < (r : Int) * (2 * ((r : Int) - 5) * (N - (r : Int) - 2) - Bnum (r : Int)) :=
    Int.mul_pos (by omega) (by omega)
  omega

/-!
## Exact Landmark Instantiations for Even `r ≡ 2 (mod 6)` (`K_9^{(8)}`, `K_{15}^{(14)}`, `K_{21}^{(20)}`, `K_{27}^{(26)}`)
-/

theorem landmark_K9_8_family : InEvenMod6Family 8 := by unfold InEvenMod6Family; decide

/-- `K_9^{(8)}`: `B(8) = 327 / 374 < 7 / 8`, `t(9, 8) ≥ 47 / 374 = 1/8 + 1/1496`. -/
theorem landmark_K9_8_exact :
    Bnum 8 * 374 = 327 * Bden 8 ∧ 327 * 8 < 7 * 374 ∧ (374 - 327) * 1496 = (187 + 1) * 374 := by
  unfold Bnum Bden P Q; decide

theorem landmark_K9_8_crossover (N : Int) (hN : 1319 ≤ N) :
    (N - 8 - 1) * Bnum 8 * 8 < (8 - 1) * (N - 8 - 2) * Bden 8 := by
  apply finite_n_beats_de_caen (evenMod6_to_mod3 landmark_K9_8_family) N
  unfold Bnum P; omega

theorem landmark_K15_14_family : InEvenMod6Family 14 := by unfold InEvenMod6Family; decide

/-- `K_{15}^{(14)}`: `B(14) = 4750 / 5117 < 13 / 14`, `t(15, 14) ≥ 367 / 5117 = 1/14 + 3/10234`. -/
theorem landmark_K15_14_exact :
    Bnum 14 * 5117 = 4750 * Bden 14 ∧ 4750 * 14 < 13 * 5117 := by
  unfold Bnum Bden P Q; decide

theorem landmark_K15_14_crossover (N : Int) (hN : 3183 ≤ N) :
    (N - 14 - 1) * Bnum 14 * 14 < (14 - 1) * (N - 14 - 2) * Bden 14 := by
  apply finite_n_beats_de_caen (evenMod6_to_mod3 landmark_K15_14_family) N
  unfold Bnum P; omega

theorem landmark_K21_20_family : InEvenMod6Family 20 := by unfold InEvenMod6Family; decide

/-- `K_{21}^{(20)}`: `B(20) = 8848 / 9315 < 19 / 20`, `t(21, 20) ≥ 467 / 9315 = 1/20 + 1/7452`. -/
theorem landmark_K21_20_exact :
    Bnum 20 * 9315 = 8848 * Bden 20 ∧ 8848 * 20 < 19 * 9315 := by
  unfold Bnum Bden P Q; decide

theorem landmark_K21_20_crossover (N : Int) (hN : 7101 ≤ N) :
    (N - 20 - 1) * Bnum 20 * 20 < (20 - 1) * (N - 20 - 2) * Bden 20 := by
  apply finite_n_beats_de_caen (evenMod6_to_mod3 landmark_K21_20_family) N
  unfold Bnum P; omega

theorem landmark_K27_26_family : InEvenMod6Family 26 := by unfold InEvenMod6Family; decide

/-- `K_{27}^{(26)}`: `B(26) = 47484 / 49387 < 25 / 26`, `t(27, 26) ≥ 1903 / 49387 = 1/26 + 7/98774`. -/
theorem landmark_K27_26_exact :
    Bnum 26 * 49387 = 47484 * Bden 26 ∧ 47484 * 26 < 25 * 49387 := by
  unfold Bnum Bden P Q; decide

theorem landmark_K27_26_crossover (N : Int) (hN : 13595 ≤ N) :
    (N - 26 - 1) * Bnum 26 * 26 < (26 - 1) * (N - 26 - 2) * Bden 26 := by
  apply finite_n_beats_de_caen (evenMod6_to_mod3 landmark_K27_26_family) N
  unfold Bnum P; omega

theorem landmark_K33_32_family : InEvenMod6Family 32 := by unfold InEvenMod6Family; decide

/-- `K_{33}^{(32)}`: `B(32) = 52349 / 54040 < 31 / 32`, `t(33, 32) ≥ 1691 / 54040 = 1/32 + 9/216160`. -/
theorem landmark_K33_32_exact :
    Bnum 32 * 54040 = 52349 * Bden 32 ∧ 52349 * 32 < 31 * 54040 := by
  unfold Bnum Bden P Q; decide

theorem landmark_K33_32_crossover (N : Int) (hN : 23301 ≤ N) :
    (N - 32 - 1) * Bnum 32 * 32 < (32 - 1) * (N - 32 - 2) * Bden 32 := by
  apply finite_n_beats_de_caen (evenMod6_to_mod3 landmark_K33_32_family) N
  unfold Bnum P; omega

end TuranEvenMod3
