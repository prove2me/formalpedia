-- Prove2me | solution 1 for GlobalTheory.SumDeg.psiIn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:01:20.397089+00:00
-- url     : https://prove2.me/submissions/b885beb9-d054-42d2-9052-223a917600d9

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Theorems.hex_45.hex_69.Thm_GlobalTheory_SumDeg_gm_extAt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_74.hex_b2.Thm_GlobalTheory_PsiInPow_gs_of_psiIn
import Theorems.hex_d0.hex_e0.Thm_GlobalTheory_PsiInPow_psiIn_of_gs
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumProd
open GlobalTheory GlobalTheory.SumDeg
variable {R : Type} [CommRing R] [IsDomain R] (D₁ D₂ : DegPre R) (P : PolAV (Spec (CommRingCat.of R)))
  (a₁ : P.A ⟶ D₁.P.A) (a₂ : P.A ⟶ D₂.P.A) [IsMonHom a₁] [IsMonHom a₂]
variable [IsIso (lift a₁ a₂)]
variable (h : P.L = sL D₁ D₂ P a₁ a₂)
namespace GlobalTheory.SumDeg
theorem _root_.solution (x : D₁.X × D₂.X) (I₁ I₂ : Ideal R) (H₁ : D₁.PsiIn x.1 I₁) (H₂ : D₂.PsiIn x.2 I₂) :
    (sumPre D₁ D₂ P a₁ a₂ h).PsiIn x (I₁ * I₂) := by
  refine PsiInPow.psiIn_of_gs (sumPre D₁ D₂ P a₁ a₂ h) x _ fun q V hV hle z hz => ?_
  have c₁ : (sC D₁ D₂ P a₁ a₂ x).left ≫ a₁.left = (D₁.c x.1).left := by
    rw [← Over.comp_left, sC, pairPt_fst]
  have c₂ : (sC D₁ D₂ P a₁ a₂ x).left ≫ a₂.left = (D₂.c x.2).left := by
    rw [← Over.comp_left, sC, pairPt_snd]
  obtain ⟨r₁, hr₁, e₁⟩ := PsiInPow.gs_of_psiIn D₁ _ _ H₁ (q.1 ⟨⟩) V hV (fun y hy =>
    (congrArg (fun m => m y ∈ D₁.P.L.U (q.1 ⟨⟩)) c₁).mp (Set.mem_iInter.1 (hle hy).1 ⟨⟩)) z hz
  obtain ⟨r₂, hr₂, e₂⟩ := PsiInPow.gs_of_psiIn D₂ _ _ H₂ (q.2 ⟨⟩) V hV (fun y hy =>
    (congrArg (fun m => m y ∈ D₂.P.L.U (q.2 ⟨⟩)) c₂).mp (Set.mem_iInter.1 (hle hy).2 ⟨⟩)) z hz
  refine ⟨r₁ * r₂, by rw [Ideal.map_mul]; exact Ideal.mul_mem_mul hr₁ hr₂, ?_⟩
  refine (gs_mul _ _ _ hz _ _).trans ((congrArg₂ (· * ·) e₁ e₂).trans ((Units.val_mul _ _).symm.trans
    (congrArg Units.val (Eq.symm ?_))))
  exact gm_extAt D₁.P.L D₂.P.L a₁.left a₂.left _ (-1) _ (ptK_fst D₁ D₂ P a₁ a₂ x) (D₁.psi x.1)
      _ (ptK_snd D₁ D₂ P a₁ a₂ x) (D₂.psi x.2) (𝟙 _) z q (hle hz)
end GlobalTheory.SumDeg
