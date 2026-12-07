-- Prove2me | solution 1 for GlobalTheory.T.integrableOn_poincareAreaDensity_punctured_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:39:35.263699+00:00
-- url     : https://prove2.me/submissions/cd122360-edb9-4a7c-9b36-aaa7243ae653

import Mathlib
import Definitions.hex_ee.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPoincareAreaDensityPuncturedDisc
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPoincareAreaDensityPuncturedDiscStatement
import Theorems.hex_f5.hex_87.Thm_GlobalTheory_GoodTop_integrableOn_poincare_disc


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
theorem _root_.solution : IntegrableOn (fun z : ℂ => (‖z‖ * |Real.log ‖z‖|)⁻¹ ^ 2) (Metric.closedBall 0 (1 / 2)) := by
  first | exact @GlobalTheory.GoodTop.integrableOn_poincare_disc | exact GlobalTheory.GoodTop.integrableOn_poincare_disc | (intros; apply GlobalTheory.GoodTop.integrableOn_poincare_disc <;> assumption)
end _root_.GlobalTheory.T
