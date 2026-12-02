-- Prove2me | solution 1 for StochMatchQuery.Union.claim_7_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:32:55.064353+00:00
-- url     : https://prove2.me/submissions/7e56e5d8-4658-4912-a75d-973aedcc2b81

import Definitions.hex_89.hex_75.Def_StochMatchQuery_Union_Round
import Definitions.hex_0a.hex_4b.Def_StochMatchQuery_Union_Thresholds

section
open MeasureTheory ProbabilityTheory ProphetMatchingEFGT

namespace StochMatchQuery.Union
noncomputable section
open Classical

namespace Dev.C72

theorem cov_nonneg (s h : ℝ) (hs : 0 < s) : 0 ≤ covarianceBound s h := by
  unfold covarianceBound
  exact Finset.sum_nonneg (fun j _ => pow_nonneg (div_nonneg (by norm_num) hs.le) j)

theorem acc_pos (eps : ℝ) (heps : 0 < eps) : 0 < accuracy eps := by
  unfold accuracy; positivity

theorem bZero_pos (h beta K : ℝ) (hh : 0 < h) (hb : 0 < beta) (hK : 0 < K) : 0 < bZero h beta K := by
  unfold bZero kappa
  apply lt_min <;> positivity

theorem thr_pos_le (eps : ℝ) (heps : 0 < eps) : ∀ i, 0 < threshold eps i ∧ threshold eps i ≤ 1 := by
  intro i
  induction i with
  | zero => simp [threshold]
  | succ i ih =>
    have hK : 0 < 1 + covarianceBound (threshold eps i) (accuracy eps) := by
      have := cov_nonneg (threshold eps i) (accuracy eps) ih.1
      linarith
    have hb := bZero_pos (accuracy eps) (accuracy eps) _ (acc_pos eps heps) (acc_pos eps heps) hK
    rw [threshold]
    refine ⟨lt_min (by linarith [ih.1]) hb, ?_⟩
    exact le_trans (min_le_left _ _) (by linarith [ih.1, ih.2])

end Dev.C72

theorem chk_claim_7_2 (eps : ℝ) (heps : 0 < eps ∧ eps < 1) :
    (∀ i < bandCount eps,
      (threshold eps i ≤ 1 ∧ 0 < threshold eps i ∧ 1 ≤ thresholdK eps i ∧
       threshold eps (i+1) ≤ threshold eps i / 2 ∧ threshold eps i / 2 < threshold eps i) ∧
      threshold eps (i+1) ≤ bZero (accuracy eps) (accuracy eps) (thresholdK eps i)) := by
  intro i _
  obtain ⟨hp, hl⟩ := Dev.C72.thr_pos_le eps heps.1 i
  refine ⟨⟨hl, hp, ?_, ?_, by linarith⟩, ?_⟩
  · unfold thresholdK; linarith [Dev.C72.cov_nonneg (threshold eps i) (accuracy eps) hp]
  · rw [threshold]; exact min_le_left _ _
  · rw [threshold]; exact min_le_right _ _

end
end StochMatchQuery.Union
end

theorem solution : type_of% @StochMatchQuery.Union.chk_claim_7_2 := @StochMatchQuery.Union.chk_claim_7_2
