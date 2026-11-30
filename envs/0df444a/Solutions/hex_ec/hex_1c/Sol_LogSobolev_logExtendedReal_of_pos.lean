-- Prove2me | solution 1 for LogSobolev.logExtendedReal_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:17.447156+00:00
-- url     : https://prove2.me/submissions/39001835-18e6-4388-ba35-d77985acf0cf

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
attribute [local simp] LogSobolev.logExtendedReal_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution {x : ℝ} (hx : 0 < x) : logExtendedReal x = (Real.log x : EReal) := by
  simp only [logExtendedReal]
  rw [ENNReal.log_ofReal_of_pos hx]
end LogSobolev
