-- Prove2me | solution 1 for GlobalTheory.RiemProd.pull_diag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:22:36.187574+00:00
-- url     : https://prove2.me/submissions/8c7e3c62-a061-4e60-be1c-f237db18b38e

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDualFormIndep
import Definitions.hex_b8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataProductProjection
import Theorems.hex_5f.hex_8c.Thm_GlobalTheory_RiemProd_lam_eq_pull
import Theorems.hex_42.hex_15.Thm_GlobalTheory_RiemProd_lift_sqMap_fst
import Theorems.hex_75.hex_9a.Thm_GlobalTheory_RiemProd_lift_sqMap_snd
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_TorusCoord_IsPointOf_isPull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
open MonObj
open GlobalTheory.CechPic (Pic cls lam)
noncomputable section
open GlobalTheory GlobalTheory.RiemProd
open RiemIndep
variable {S : Scheme.{0}} {y : Sp ℂ ⟶ S}
namespace GlobalTheory.RiemProd
theorem _root_.solution {P Q : PPAS S} (d : P.RiemannData y) (b : Q.RiemannData y) (π : P.A ⟶ Q.A)
    (ψ : d.B ⟶ b.B) (e : ψ.left ≫ b.φ = d.φ ≫ π.left) :
    CechPic.pull ((lift (𝟙 d.B) (𝟙 d.B)).left ≫ sqMap d.isPull.1.w) (CechPic.pull (π ⊗ₘ π).left Q.c) =
      lam (cls b.L b.isLB) ψ ψ := by
  rw [lam_eq_pull d b ψ, ← CechPic.pull_comp]
  refine congrArg (fun f => CechPic.pull f Q.c) ?_
  have tf : (π ⊗ₘ π).left ≫ pullback.fst Q.A.hom Q.A.hom = pullback.fst P.A.hom P.A.hom ≫ π.left :=
    congrArg CommaMorphism.left (tensorHom_fst π π)
  have ts : (π ⊗ₘ π).left ≫ pullback.snd Q.A.hom Q.A.hom = pullback.snd P.A.hom P.A.hom ≫ π.left :=
    congrArg CommaMorphism.left (tensorHom_snd π π)
  apply pullback.hom_ext
  · rw [Category.assoc, tf, ← Category.assoc, lift_sqMap_fst d d, lift_sqMap_fst d b, e]
    rfl
  · rw [Category.assoc, ts, ← Category.assoc, lift_sqMap_snd d d, lift_sqMap_snd d b, e]
    rfl
end GlobalTheory.RiemProd
