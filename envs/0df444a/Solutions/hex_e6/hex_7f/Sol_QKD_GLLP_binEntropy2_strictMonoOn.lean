-- Prove2me | solution 1 for QKD.GLLP.binEntropy2_strictMonoOn
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:28:43.452107+00:00
-- url     : https://prove2.me/submissions/64d1fb3e-1f63-4697-a6cb-383aa292e52d

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99
open Real Set

theorem solution : StrictMonoOn binEntropy2 (Set.Icc 0 (1 / 2 : ℝ)) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc (0:ℝ) 2⁻¹ := by
    refine ⟨hx.1, ?_⟩; have := hx.2; norm_num at this ⊢; linarith
  have hy' : y ∈ Icc (0:ℝ) 2⁻¹ := by
    refine ⟨hy.1, ?_⟩; have := hy.2; norm_num at this ⊢; linarith
  have h := Real.binEntropy_strictMonoOn hx' hy' hxy
  have hlog : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
  simp only [binEntropy2]
  gcongr
