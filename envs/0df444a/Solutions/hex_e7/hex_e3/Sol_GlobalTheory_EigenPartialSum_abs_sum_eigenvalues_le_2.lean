-- Prove2me | solution 2 for GlobalTheory.EigenPartialSum.abs_sum_eigenvalues_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:49.12707+00:00
-- url     : https://prove2.me/submissions/44226e71-14e0-4f4c-8185-089dffc5eec2

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLe
import Theorems.hex_bf.hex_c9.Thm_GlobalTheory_EigenPartialSum_rank_le_two_mul
import Theorems.hex_3d.hex_be.Thm_GlobalTheory_EigenPartialSum_apply_eq_zero_of_inP
import Theorems.hex_af.hex_a1.Thm_GlobalTheory_EigenPartialSum_sum_sq_eigenvalues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenPartialSum
namespace GlobalTheory.EigenPartialSum
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : Y.IsHermitian), inP ε Y → ∀ J : Finset (Fin n), |∑ j ∈ J, hY.eigenvalues j| ≤
      Real.sqrt (2 * ((min (univ.filter fun a => ε a = true).card
        (univ.filter fun a => ε a = false).card : ℕ) : ℝ)) * Real.sqrt (hs Y) := by
  intro n ε Y hY hP J
  classical
  set q : ℕ := min (univ.filter fun a => ε a = true).card
    (univ.filter fun a => ε a = false).card with hq
  have hr : Y.rank ≤ 2 * q := by
    have h1 := rank_le_two_mul ε Y (apply_eq_zero_of_inP hP) true
    have h2 := rank_le_two_mul ε Y (apply_eq_zero_of_inP hP) false
    omega
  set S := J.filter fun j => hY.eigenvalues j ≠ 0 with hS
  have hc : S.card ≤ 2 * q := by
    refine le_trans ?_ hr
    rw [hY.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have hc' : (S.card : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hc
  have hsum : ∑ j ∈ J, hY.eigenvalues j = ∑ j ∈ S, hY.eigenvalues j :=
    (sum_filter_ne_zero J).symm
  have hsq : ∑ j ∈ S, hY.eigenvalues j ^ 2 ≤ hs Y := by
    rw [← sum_sq_eigenvalues Y hY]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [hsum, ← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt (le_trans sq_sum_le_card_mul_sum_sq ?_)
  exact mul_le_mul hc' hsq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
end GlobalTheory.EigenPartialSum
