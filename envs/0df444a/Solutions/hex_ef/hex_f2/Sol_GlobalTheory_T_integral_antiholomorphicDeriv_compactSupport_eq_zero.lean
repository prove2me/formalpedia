-- Prove2me | solution 1 for GlobalTheory.T.integral_antiholomorphicDeriv_compactSupport_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:37.202522+00:00
-- url     : https://prove2.me/submissions/0dbb2976-a954-40ab-bd5c-23ae3216cc93

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAntiholomorphicDerivCompactSupportEqZero
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAntiholomorphicDerivCompactSupportEqZeroStatement
import Theorems.hex_74.hex_9e.Thm_GlobalTheory_GoodTop_setIntegral_dbar_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (U K : Set (V n)) (g : V n → ℂ) (ξ : V n), IsOpen U → IsCompact K → K ⊆ U → ContDiffOn ℝ 1 g U → (∀ v ∈ U, v ∉ K → g v = 0) → IntegrableOn (fun v => dbar g v ξ) U ∧ ∫ v in U, dbar g v ξ = 0 := by
  first | exact @GlobalTheory.GoodTop.setIntegral_dbar_eq_zero | exact GlobalTheory.GoodTop.setIntegral_dbar_eq_zero | (intros; apply GlobalTheory.GoodTop.setIntegral_dbar_eq_zero <;> assumption)
end _root_.GlobalTheory.T
