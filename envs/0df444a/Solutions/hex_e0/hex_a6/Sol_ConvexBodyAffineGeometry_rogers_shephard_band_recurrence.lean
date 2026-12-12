-- Prove2me | solution 1 for ConvexBodyAffineGeometry.rogers_shephard_band_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:49:20.89264+00:00
-- url     : https://prove2.me/submissions/8d3f8d7f-94d5-475b-bd66-8f9570a073bb

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_81.hex_e4.Thm_ConvexBodyAffineGeometry_binomPrefix_complement
import Theorems.hex_cd.hex_88.Thm_ConvexBodyAffineGeometry_binomPrefix_mono
import Theorems.hex_8a.hex_70.Thm_ConvexBodyAffineGeometry_binomPrefix_succ_row
import Theorems.hex_d7.hex_24.Thm_ConvexBodyAffineGeometry_binom_pascal_sym
import Theorems.hex_e5.hex_d2.Thm_ConvexBodyAffineGeometry_binom_row_sum_pow2

open ConvexBodyAffineGeometry

theorem solution (n k : Nat) (hk : k < n) :
    rsBand n (k + 1) + 2 * choose (n + k) k = 2 * rsBand n k := by
  cases k with
  | zero =>
    change (if (1 : Nat) = 0 then binomPrefix (n + 1) (n + 1) else binomPrefix (n + 1) n - binomPrefix (n + 1) 0)
           + 2 * choose (n + 0) 0 = 2 * binomPrefix n n
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.add_zero]
    have hcomp := binomPrefix_complement n 1 (by omega)
    simp only [Nat.sub_self, binomPrefix] at hcomp
    have h0 := binom_pascal_sym.1 (n + 1)
    have hc0 := binom_pascal_sym.1 n
    have hrow := binom_row_sum_pow2 n
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hmono := binomPrefix_mono (n + 1) 0 n (by omega)
    simp only [binomPrefix] at hmono ⊢
    omega
  | succ k' =>
    have h1 : k' + 1 ≠ 0 := by omega
    have h2 : k' + 2 ≠ 0 := by omega
    have hstep_sub : k' + 2 - 1 = k' + 1 := by omega
    have hstep_sub1 : k' + 1 - 1 = k' := by omega
    have hgoal_eq :
        rsBand n (k' + 1 + 1) = binomPrefix (n + (k' + 2)) n - binomPrefix (n + (k' + 2)) (k' + 1) := by
      have hk2 : k' + 1 + 1 = k' + 2 := by omega
      rw [hk2]
      simp only [rsBand, h2, ↓reduceIte, hstep_sub]
    have hgoal_prev :
        rsBand n (k' + 1) = binomPrefix (n + (k' + 1)) n - binomPrefix (n + (k' + 1)) k' := by
      simp only [rsBand, h1, ↓reduceIte, hstep_sub1]
    rw [hgoal_eq, hgoal_prev]
    have hcomp1 := binomPrefix_complement n (k' + 1) (by omega)
    have hcomp2 := binomPrefix_complement n (k' + 2) (by omega)
    rw [hstep_sub1] at hcomp1
    rw [hstep_sub] at hcomp2
    have heq_nk : n + (k' + 2) = (n + (k' + 1)) + 1 := by omega
    have hpas : binomPrefix (n + (k' + 2)) (k' + 1)
                  = binomPrefix (n + (k' + 1)) (k' + 1) + binomPrefix (n + (k' + 1)) k' := by
      rw [heq_nk]
      exact binomPrefix_succ_row (n + (k' + 1)) k'
    have hpre : binomPrefix (n + (k' + 1)) (k' + 1)
                  = binomPrefix (n + (k' + 1)) k' + choose (n + (k' + 1)) (k' + 1) := rfl
    have hpow : 2 ^ (n + (k' + 2)) = 2 * 2 ^ (n + (k' + 1)) := by
      rw [heq_nk, Nat.pow_succ]; omega
    have hmono1 := binomPrefix_mono (n + (k' + 1)) k' n (by omega)
    have hmono2 := binomPrefix_mono (n + (k' + 2)) (k' + 1) n (by omega)
    omega
