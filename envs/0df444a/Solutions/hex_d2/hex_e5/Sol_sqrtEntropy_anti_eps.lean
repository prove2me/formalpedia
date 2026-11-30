-- Prove2me | solution 1 for sqrtEntropy_anti_eps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:49.763163+00:00
-- url     : https://prove2.me/submissions/5dc671f3-86f3-4085-8f6c-d34024160d16

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_91.hex_74.Thm_metricEntropy_anti_eps

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps1 eps2 : ℝ} {s : Set A}
    (heps : eps1 ≤ eps2) (hfin1 : coveringNumber eps1 s < ⊤) :
    sqrtEntropy eps2 s ≤ sqrtEntropy eps1 s :=
  Real.sqrt_le_sqrt (metricEntropy_anti_eps heps hfin1)
