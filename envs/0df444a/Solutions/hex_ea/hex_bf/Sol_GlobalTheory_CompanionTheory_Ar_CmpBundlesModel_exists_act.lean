-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CmpBundlesModel.exists_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:12:20.158917+00:00
-- url     : https://prove2.me/submissions/f9a1e9f1-0e74-496c-80b7-76e2fa50cdc1

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
import Definitions.hex_24.hex_eb.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsDiff
import Theorems.hex_b1.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_CmpBundlesModel_exists_diff
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CmpBundlesModel
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.CmpBundlesModel
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] {R : Type} [CommRing R] {x : Sp R ⟶ S} {V : Type}
    [AddCommGroup V] [Module R V] (M : LieModel G x V) {O : Type} [CommRing O] (a : OAct O G) :
    ∃ ρ : O →+* Module.End R V, M.IsActOf a.act ρ := by
  choose ρ hρ using fun o => haveI := a.hom o; exists_diff M (a.act o)
  have uniq : ∀ (g : G ⟶ G) (A B : V →ₗ[R] V), M.IsDiffOf g A → M.IsDiffOf g B → A = B :=
    fun g A B hA hB => LinearMap.ext fun e => M.inj ((hA e).trans (hB e).symm)
  have hone : ρ 1 = 1 := uniq _ _ _ (hρ 1) (fun e => by
    rw [a.one, Category.comp_id]
    rfl)
  have hmul : ∀ p q, ρ (p * q) = ρ p * ρ q := fun p q => uniq _ _ _ (hρ (p * q)) (fun e => by
    rw [mul_comm p q, a.mul, Module.End.mul_apply, hρ p (ρ q e), hρ q e, Category.assoc])
  have hadd : ∀ p q, ρ (p + q) = ρ p + ρ q := fun p q => uniq _ _ _ (hρ (p + q)) (fun e => by
    rw [LinearMap.add_apply, M.add, hρ p e, hρ q e, a.add, MonObj.comp_mul])
  have hzero : ρ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  exact ⟨{ toFun := ρ, map_one' := hone, map_mul' := hmul, map_zero' := hzero, map_add' := hadd }, hρ⟩
end GlobalTheory.CompanionTheory.Ar.CmpBundlesModel
