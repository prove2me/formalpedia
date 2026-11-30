-- Prove2me | solution 1 for P2M_PositivityTheory_Xgp_fib_hess_tl_succ__648af471b896
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:40:58.780583+00:00
-- url     : https://prove2.me/submissions/8cac7edc-1a89-4cc5-b868-be5a03ac8768

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFibHess
import Theorems.hex_f5.hex_65.Thm_PositivityTheory_Xgp_fib_hess_tl_apply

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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess
namespace PositivityTheory.Xgp.fib_hess
theorem _root_.solution (d : ℕ) (j : Fin d) :
    tl d (Complex.I • Pi.single j.succ 1) = Complex.I • Pi.single j 1 := by
  rw [tl_apply]
  ext i
  simp [Fin.tail, Pi.single_apply]
end PositivityTheory.Xgp.fib_hess
