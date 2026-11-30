-- Prove2me | solution 1 for LogSobolev.logExtendedReal_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:09.124168+00:00
-- url     : https://prove2.me/submissions/4c809cc9-14a7-4ff6-9514-5fca67e3cbfc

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
theorem _root_.solution {x : ℝ} (hx : x ≤ 0) : logExtendedReal x = ⊥ := by
  simp only [logExtendedReal, ENNReal.ofReal_eq_zero.mpr hx, ENNReal.log_zero]
end LogSobolev
