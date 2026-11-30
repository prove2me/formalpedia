-- Prove2me | solution 1 for PositivityTheory.Xgp.per_cell.inj_LL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:00:31.018882+00:00
-- url     : https://prove2.me/submissions/cd660ac7-05d9-4bbc-b144-90da724d1373

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Theorems.hex_e8.hex_e6.Thm_PositivityTheory_Xgp_per_cell_zMat_zero
import Theorems.hex_48.hex_52.Thm_PositivityTheory_Xgp_per_cell_up_apply
import Theorems.hex_4c.hex_af.Thm_PositivityTheory_Xgp_per_cell_up_tri
import Theorems.hex_90.hex_be.Thm_PositivityTheory_Xgp_per_cell_key
import Theorems.hex_e4.hex_29.Thm_PositivityTheory_Xgp_per_cell_LL_apply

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
theorem _root_.solution {b₀ : Matrix (Fin N) (Fin N) ℂ} (hb : b₀.BlockTriangular id) (hd : IsUnit b₀.det) :
    Function.Injective (LL b₀) := by
  refine (injective_iff_map_eq_zero (LL b₀)).2 fun M hM => ?_
  have h := LL_apply b₀ M
  rw [hM] at h
  have h0 : low M = 0 := (key b₀ _ hb hd (up_tri M) _).2 (by
    rw [← h]
    intro a b _
    simp [Matrix.mul_apply])
  rw [h0, zMat_zero, Matrix.zero_mul, zero_add] at h
  funext a b
  by_cases hab : b < a
  · exact congrFun h0 ⟨(b, a), hab⟩
  · have := congrFun (congrFun h a) b
    rw [Matrix.of_apply, Matrix.of_apply, up_apply, if_neg hab] at this
    exact this.symm
end PositivityTheory.Xgp.per_cell
