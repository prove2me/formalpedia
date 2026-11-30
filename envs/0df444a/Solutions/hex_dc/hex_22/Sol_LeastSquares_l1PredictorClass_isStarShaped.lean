-- Prove2me | solution 1 for LeastSquares.l1PredictorClass_isStarShaped
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:06.385528+00:00
-- url     : https://prove2.me/submissions/aa89fe00-bf0e-4980-94cc-53ff191a36f8

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Theorems.hex_f1.hex_99.Thm_LeastSquares_zero_mem_l1PredictorClass
import Theorems.hex_3a.hex_27.Thm_LeastSquares_smul_mem_l1PredictorClass

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {R : ℝ} (hR : 0 ≤ R) :
    IsStarShaped (l1PredictorClass d R) := by
  constructor
  · exact zero_mem_l1PredictorClass hR
  · intro h hh α hα_pos hα_le
    exact smul_mem_l1PredictorClass hh hα_pos hα_le
end LeastSquares
