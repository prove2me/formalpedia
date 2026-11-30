-- Prove2me | solution 1 for PositivityTheory.Xgp.per_cell.der_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:08:50.31984+00:00
-- url     : https://prove2.me/submissions/43509bc9-1268-4cbf-8ce1-b6c18830b16e

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Theorems.hex_ae.hex_9b.Thm_PositivityTheory_Xgp_per_cell_ent_apply
import Theorems.hex_e8.hex_e6.Thm_PositivityTheory_Xgp_per_cell_zMat_zero
import Theorems.hex_48.hex_79.Thm_PositivityTheory_Xgp_per_cell_an_pow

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
theorem _root_.solution (k : ℕ) (a b : Fin N) :
    HasFDerivAt (fun z => (zMat N z ^ k) a b) (if k = 1 then ent a b else 0) 0 := by
  cases k with
  | zero => simpa using hasFDerivAt_const _ _
  | succ k =>
    simp only [pow_succ, Matrix.mul_apply, ← ent_apply]
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ =>
      ((an_pow k a c 0).differentiableAt.hasFDerivAt).mul ((ent c b).hasFDerivAt (x := 0))
    refine HasFDerivAt.congr_fderiv h (Eq.symm ?_)
    rw [zMat_zero]
    cases k with
    | zero => simp [Matrix.one_apply]
    | succ k => simp
end PositivityTheory.Xgp.per_cell
