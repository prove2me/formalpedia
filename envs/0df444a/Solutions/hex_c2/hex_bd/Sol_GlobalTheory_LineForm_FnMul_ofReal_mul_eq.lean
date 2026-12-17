-- Prove2me | solution 1 for GlobalTheory.LineForm.FnMul.ofReal_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:34:22.828341+00:00
-- url     : https://prove2.me/submissions/1fce9758-85bb-4c16-8b22-bfadfbd5b43b

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
import Definitions.hex_69.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompact
import Definitions.hex_7b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralOfContinuous
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal
open GlobalTheory.CxForm GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.FnMul
variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
namespace GlobalTheory.LineForm.FnMul
theorem _root_.solution (a b : ℝ) : ENNReal.ofReal (a * b) =
    ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal (-a) * ENNReal.ofReal (-b) := by
  rcases le_total 0 a with ha | ha
  · rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_of_nonpos (neg_nonpos.2 ha), zero_mul, add_zero]
  · rw [← neg_mul_neg, ENNReal.ofReal_mul (neg_nonneg.2 ha), ENNReal.ofReal_of_nonpos ha, zero_mul, zero_add]
end GlobalTheory.LineForm.FnMul
