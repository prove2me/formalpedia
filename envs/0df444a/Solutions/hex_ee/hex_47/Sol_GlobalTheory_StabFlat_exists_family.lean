-- Prove2me | solution 1 for GlobalTheory.StabFlat.exists_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:25.442686+00:00
-- url     : https://prove2.me/submissions/cdbc5985-8a65-4591-bd27-269c6dafed3d

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProjStatement
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPull
import Definitions.hex_af.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSMulRegularCokerDualMapOfExactFibres
import Definitions.hex_d7.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CyclicIdeal
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplexStatement
import Definitions.hex_eb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocalizationOfIsStandardSmooth
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatKernelPolarisationCosetsOverDVR
import Theorems.hex_e1.hex_5a.Thm_GlobalTheory_StabFlat_pull_dcl
import Theorems.hex_dd.hex_b6.Thm_GlobalTheory_StabFlat_gen_lam_iff
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_StabFlat_dcl_primitive
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.StabFlat
open GlobalTheory.CechPic
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {L O : LB B.left}
namespace GlobalTheory.StabFlat
theorem _root_.solution (hL : L.IsLB) (hO : O.IsLB) (hΘ : ∃ t : LB.Gen (Theta B L), t.IsGen)
    (hu : ∃ u : LB.Gen (abelian₂ B O), u.IsGen) {S' : Scheme.{0}} (t : S' ⟶ S) (a : Over.mk t ⟶ B) :
    ∃ (F : LB ((Over.pullback t).obj B).left) (hF : F.IsLB),
      (∃ u : LB.Gen (abelian₂ ((Over.pullback t).obj B) F), u.IsGen) ∧
      ∀ (W : Over S) (π : W.left ⟶ ((Over.pullback t).obj B).left) (x b : W ⟶ B),
        x.left = π ≫ pullback.snd B.hom t ≫ a.left → b.left = π ≫ pullback.fst B.hom t →
        CechPic.pull π (cls F hF) = dcl (cls L hL) (cls O hO) x b := by
  let T₀ : Over S := Over.mk (pullback.snd B.hom t ≫ t)
  let X : T₀ ⟶ B := Over.homMk (pullback.snd B.hom t ≫ a.left) (by
    rw [Category.assoc, Over.w a]; rfl)
  let P : T₀ ⟶ B := Over.homMk (pullback.fst B.hom t) pullback.condition
  obtain ⟨F, hF, e⟩ := cls_surj (dcl (cls L hL) (cls O hO) X P)
  have key : ∀ (W : Over S) (π : W.left ⟶ ((Over.pullback t).obj B).left) (x b : W ⟶ B),
      x.left = π ≫ pullback.snd B.hom t ≫ a.left → b.left = π ≫ pullback.fst B.hom t →
      CechPic.pull π (cls F hF) = dcl (cls L hL) (cls O hO) x b := by
    intro W π x b hx hb
    let h : W ⟶ T₀ := Over.homMk π (by
      rw [← Over.w b, hb, Category.assoc]
      exact congrArg (π ≫ ·) pullback.condition.symm)
    have e₁ : h ≫ X = x := Over.OverMorphism.ext hx.symm
    have e₂ : h ≫ P = b := Over.OverMorphism.ext hb.symm
    exact (congrArg (CechPic.pull π) e).trans ((pull_dcl _ _ h X P).trans (by rw [e₁, e₂]))
  refine ⟨F, hF, ?_, key⟩
  let B' := (Over.pullback t).obj B
  refine (gen_lam_iff (B := B') hF).2 ?_
  let ρ := pushHom (isGrpPullback_pullback B t) (B' ⊗ B')
  let x : Over.mk ((B' ⊗ B').hom ≫ t) ⟶ B := Over.homMk ((B' ⊗ B').hom ≫ a.left) (by
    rw [Category.assoc, Over.w a]; rfl)
  have k : ∀ u : B' ⊗ B' ⟶ B', CechPic.pull u.left (cls F hF) = dcl (cls L hL) (cls O hO) x (ρ u) := fun u =>
    key (Over.mk ((B' ⊗ B').hom ≫ t)) u.left x (ρ u) (by
      rw [← Category.assoc]
      exact congrArg (· ≫ a.left) (Over.w u).symm) rfl
  have z := dcl_primitive hL hO hΘ hu x (ρ (fst B' B')) (ρ (snd B' B'))
  rw [← map_mul ρ, ← map_one ρ, ← k, ← k, ← k, ← k] at z
  exact z
end GlobalTheory.StabFlat
