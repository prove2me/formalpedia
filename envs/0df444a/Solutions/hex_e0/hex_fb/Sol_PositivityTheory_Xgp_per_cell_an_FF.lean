-- Prove2me | solution 1 for PositivityTheory.Xgp.per_cell.an_FF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:25:13.58626+00:00
-- url     : https://prove2.me/submissions/98da773a-a12a-45b2-bb9d-efe9fa015c5e

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Theorems.hex_44.hex_99.Thm_PositivityTheory_Xgp_per_cell_an_cell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_cell
variable {N : ℕ}
namespace PositivityTheory.Xgp.per_cell
theorem _root_.solution (M : Fin N → Fin N → ℂ) : AnalyticAt ℂ (FF (N := N)) M := by
  refine analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => ?_
  simp only [FF, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun c _ => AnalyticAt.fun_mul ?_ ?_
  · exact (an_cell a c _).comp (low.analyticAt M)
  · exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (up.analyticAt M) c) b
end PositivityTheory.Xgp.per_cell
