-- Prove2me | solution 1 for LogSobolev.logExtendedReal_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:20.862823+00:00
-- url     : https://prove2.me/submissions/c186f724-af2f-4a13-baf1-5a240b19962c

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution : Measurable logExtendedReal := by
  unfold logExtendedReal
  exact ENNReal.measurable_log.comp ENNReal.measurable_ofReal
end LogSobolev
