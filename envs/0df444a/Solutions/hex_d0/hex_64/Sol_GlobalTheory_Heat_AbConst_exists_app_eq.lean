-- Prove2me | solution 1 for GlobalTheory.Heat.AbConst.exists_app_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:56:25.110293+00:00
-- url     : https://prove2.me/submissions/e8a9b8dc-2870-498a-9209-87652945021e

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_de.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqZeroOfValR
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRayQuotient
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_db.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartConst
import Theorems.hex_2a.hex_64.Thm_GlobalTheory_Heat_AbConst_valR_appLE
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_Heat_AbConst_surjective_q
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_Heat_AbConst_valR_eq_of_isWt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_FunDescent_exists_app_eq
import Theorems.hex_10.hex_47.Thm_GlobalTheory_GenericExtend_exists_app_eq
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_HolHom_valR_appLE
import Theorems.hex_61.hex_c1.Thm_GlobalTheory_InteriorKS_app_eq_zero_of_valR
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_cc.hex_cb.Thm_GlobalTheory_RayEv_Ray_smooth_q
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_ZH_CrdMove_valR_appLE
import Theorems.hex_89.hex_9a.Thm_GlobalTheory_ZH_FibTorus_exists_app_eq
import Theorems.hex_9f.hex_76.Thm_GlobalTheory_ZH_FormCount_valR_appLE
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b7.hex_b4.Thm_P2M_GlobalTheory_Heat_WtAlg_valR_sub__701f1bce8aa1
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Heat GlobalTheory.Heat.AbConst
open GlobalTheory.KS.GlueDer
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X]
  {oa : Q.OAct O} (Y : Ray oa)
namespace GlobalTheory.Heat.AbConst
theorem _root_.solution {V : Q.P.A.left.Opens} {f : Γ(Y.H.left, Y.q.left ⁻¹ᵁ V)} (hf : IsWt Y 0 _ f) :
    ∃ a, (Y.q.left.app V).hom a = f := by
  have := Y.smooth_q
  have := (surjective_q Y).1
  have := (surjective_q Y).2
  refine FunDescent.exists_app_eq Y.q.left V f fun Z g₁ g₂ h₁ h₂ e => ?_
  rw [← sub_eq_zero]
  refine InteriorKS.app_eq_zero_of_valR (𝟙 Z) ⊤ _ fun Ω _ => ?_
  have key : ∀ (g : Z ⟶ Y.H.left) (h : ⊤ ≤ g ⁻¹ᵁ (Y.q.left ⁻¹ᵁ V)),
      valR (chart Ω ≫ 𝟙 Z) ⊤ ((g.appLE _ ⊤ h).hom f) = valR (chart Ω ≫ g) _ f := fun g h => by
    rw [Category.comp_id, valR_appLE _ _ _ _ _ le_top]
  refine (WtAlg.valR_sub' (chart Ω ≫ 𝟙 Z) ⊤ le_top _ _).trans ?_
  rw [key, key, sub_eq_zero]
  exact valR_eq_of_isWt Y hf _ _ (fun p _ => h₂ (Set.mem_univ (chart Ω p))) (fun p _ => h₁ (Set.mem_univ (chart Ω p)))
    (by rw [Category.assoc, Category.assoc, e])
end GlobalTheory.Heat.AbConst
