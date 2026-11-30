-- Prove2me | solution 1 for GlobalTheory.ConstTheta.lb_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:02:20.002249+00:00
-- url     : https://prove2.me/submissions/1dd74b96-89c8-4298-b131-b832af6234e9

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_0a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SubsingletonSpDualNumber
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_c5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbers
import Theorems.hex_94.hex_48.Thm_GlobalTheory_ConstTheta_lam_push
import Theorems.hex_ea.hex_31.Thm_GlobalTheory_ConstTheta_lam_eq_zero
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ConstTheta
open GlobalTheory.CechPic
variable {K : Type} [Field K]
variable {A : Over (Sp (DualNumber K))} {A₀ : Over (Sp K)} [GrpObj A] [GrpObj A₀] {io : A₀.left ⟶ A.left}
  {ψ : A.left ⟶ A₀.left}
namespace GlobalTheory.ConstTheta
theorem _root_.solution [IsCommMonObj A] (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme A)
    (hi : IsGrpPullback A₀ A (spMap (TrivSqZeroExt.fstHom K K K).toRingHom) io)
    (hψ : IsGrpPullback A A₀ (spMap (algebraMap K (DualNumber K))) ψ) (e : io ≫ ψ = 𝟙 _)
    (w : A ⟶ A) (w₀ : A₀ ⟶ A₀) (h₁ : w₀.left ≫ io = io ≫ w.left) (h₂ : w.left ≫ ψ = ψ ≫ w₀.left)
    {L : LB A.left} {L₀ : LB A₀.left} (hL : L.IsLB) (hL₀ : L₀.IsLB) (h₀ : LBIso L₀ (L.pull io))
    (hp : LBIso L (cubeLB A ![𝟙 A, w] L)) : LBIso L (L₀.pull ψ) := by
  have e₀ : cls L₀ hL₀ = pull io (cls L hL) := (cls_eq_iff _ (pull_isLB hL io)).2 h₀
  have p : cls L hL = lam (cls L hL) (𝟙 A) w :=
    ((cls_eq_iff hL (LB.isLB_linComb hL _ _)).2 hp).trans (cls_cube_two hL _ _ _)
  have p₀ : cls L₀ hL₀ = lam (cls L₀ hL₀) (𝟙 A₀) w₀ := by
    rw [e₀, lam_push hi _ w₀ w h₁, ← p]
  have z := lam_eq_zero hG hA hi.1 (cls L hL - pull ψ (cls L₀ hL₀))
    (by rw [map_sub, ← pull_comp, e, pull_id, e₀, sub_self]) (𝟙 A) w
  have z' : lam (cls L hL) (𝟙 A) w - lam (pull ψ (cls L₀ hL₀)) (𝟙 A) w = 0 := by
    refine Eq.trans ?_ z
    simp only [lam, map_sub]
    abel
  rw [lam_push hψ _ w w₀ h₂, ← p, ← p₀, sub_eq_zero] at z'
  exact (cls_eq_iff hL (pull_isLB hL₀ ψ)).1 z'
end GlobalTheory.ConstTheta
