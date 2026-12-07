-- Prove2me | solution 1 for GlobalTheory.T.polarisedTopChernCoeff_update_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:47:08.386863+00:00
-- url     : https://prove2.me/submissions/7e180f78-2123-4012-8c81-cb36055c39a7

import Mathlib
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateSmul
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_d4.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateSmulStatement
import Theorems.hex_d9.hex_47.Thm_GlobalTheory_GoodTop_mixTop_update_smul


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
theorem _root_.solution : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (K : Fin n → EndValuedForm11Coeffs n r) (j : Fin n) (t : ℂ) (L : EndValuedForm11Coeffs n r), mixTop (Function.update K j (t • L)) = t * mixTop (Function.update K j L) := by
  first | exact @GlobalTheory.GoodTop.mixTop_update_smul | exact GlobalTheory.GoodTop.mixTop_update_smul | (intros; apply GlobalTheory.GoodTop.mixTop_update_smul <;> assumption)
end _root_.GlobalTheory.T
