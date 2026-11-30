-- Prove2me | solution 1 for dudleyIntegrand_anti_eps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:35.831163+00:00
-- url     : https://prove2.me/submissions/3fec78d3-a966-4404-8b4d-0ea4d2391992

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_d2.hex_e5.Thm_sqrtEntropy_anti_eps

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps1 eps2 : ℝ} {s : Set A}
    (heps : eps1 ≤ eps2) (hfin1 : coveringNumber eps1 s < ⊤) :
    dudleyIntegrand eps2 s ≤ dudleyIntegrand eps1 s :=
  ENNReal.ofReal_le_ofReal (sqrtEntropy_anti_eps heps hfin1)
