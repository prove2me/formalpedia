-- Prove2me | solution 1 for ChoresWMMS.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:12:00.679005+00:00
-- url     : https://prove2.me/submissions/ac39fafe-b45e-43ac-983d-da23163c53b8

import Theorems.hex_aa.hex_99.Thm_ChoresWMMS_lemma_3
import Theorems.hex_05.hex_cb.Thm_ChoresWMMS_lemma_4

namespace ChoresWMMS

theorem formula_ge_one' (α : ℝ) (hα : 1 ≤ α) : 1 ≤ twoAgentFormula α := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hα0 : 0 < α := by linarith
  unfold twoAgentFormula
  split_ifs with c1 c2 c3
  · linarith
  · have : 0 < 1 / (2 * α) := by positivity
    linarith
  · push Not at c2; nlinarith
  · have : 0 < 1 / α := by positivity
    linarith

end ChoresWMMS

open ChoresWMMS

theorem solution (α : ℝ) (hα : 1 ≤ α) :
    IsGreatest (worstCaseRatios α) (twoAgentFormula α) := by
  have hf1 := formula_ge_one' α hα
  constructor
  · obtain ⟨m, I, hV, -, hw, hp0, hp1, hR⟩ := lemma_3 α hα
    refine ⟨m, I, hV, hw, ⟨hf1, lemma_4 α hα I hV hw⟩, ?_⟩
    rintro ρ ⟨-, A, hA⟩
    refine (hR A).trans (max_le ?_ ?_)
    · rw [div_le_iff₀ hp0]; exact hA 0
    · rw [div_le_iff₀ hp1]; exact hA 1
  · rintro r ⟨m, I, hV, hw, hopt⟩
    exact hopt.2 ⟨hf1, lemma_4 α hα I hV hw⟩
