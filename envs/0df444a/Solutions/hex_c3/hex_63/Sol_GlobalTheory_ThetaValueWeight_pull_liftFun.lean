-- Prove2me | solution 1 for GlobalTheory.ThetaValueWeight.pull_liftFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:48:47.951967+00:00
-- url     : https://prove2.me/submissions/d04efecf-cb75-41ac-835d-b7de72ad6971

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_c3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHomStatement
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSectionStatement
import Definitions.hex_b7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChangeStatement
import Definitions.hex_f7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueWeightTriangularFrame
import Theorems.hex_a8.hex_ab.Thm_GlobalTheory_FramedBaseChange_appLE_eq_of_eq
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaValueWeight
variable {X : Scheme.{0}} (A : Over X) [GrpObj A]
namespace GlobalTheory.ThetaValueWeight
theorem _root_.solution {T : Over X} (ψ : T ⊗ A ⟶ T ⊗ A) (hψ : ψ ≫ fst T A = fst T A)
    {W W' : (T ⊗ A).left.Opens} (h : W' ≤ ψ.left ⁻¹ᵁ W) (r : Γ(T.left, ⊤)) :
    ((T ⊗ A).left.presheaf.map (homOfLE h).op).hom ((ψ.left.app W).hom (liftFun A W r)) = liftFun A W' r := by
  have e : ψ.left ≫ (fst T A).left = (fst T A).left := by rw [← Over.comp_left, hψ]
  have h₁ : W ≤ (fst T A).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have h₂ : W' ≤ (fst T A).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  change ((fst T A).left.appLE ⊤ W h₁ ≫ ψ.left.appLE W W' h).hom r = ((fst T A).left.appLE ⊤ W' h₂).hom r
  exact congrArg (fun f => (CommRingCat.Hom.hom f) r)
    ((Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans (FramedBaseChange.appLE_eq_of_eq e _ _ _ _))
end GlobalTheory.ThetaValueWeight
