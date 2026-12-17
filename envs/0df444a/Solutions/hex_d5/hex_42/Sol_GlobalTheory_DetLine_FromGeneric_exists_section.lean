-- Prove2me | solution 1 for GlobalTheory.DetLine.FromGeneric.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:29:31.018356+00:00
-- url     : https://prove2.me/submissions/6b24c48f-6009-49d9-9ff4-143b97d43bf2

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPtCompClosedPoint
import Theorems.hex_b8.hex_bb.Thm_GlobalTheory_DetLine_FromGeneric_IsVal_isUnit
import Theorems.hex_a2.hex_1e.Thm_GlobalTheory_DetLine_FromGeneric_exists_coord
import Theorems.hex_61.hex_09.Thm_GlobalTheory_DetLine_FromGeneric_chg_isUnit
import Theorems.hex_5b.hex_79.Thm_GlobalTheory_DetLine_FromGeneric_factor_spec
import Theorems.hex_58.hex_ca.Thm_GlobalTheory_DetLine_FromGeneric_factor_comp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3c.hex_68.Thm_GlobalTheory_AbelianLocusNormalisation_exists_pull
import Theorems.hex_77.hex_1b.Thm_GlobalTheory_AmpPull_exists_pull
import Theorems.hex_25.hex_44.Thm_GlobalTheory_BaseExpansionExists_exists_pull
import Theorems.hex_f1.hex_66.Thm_GlobalTheory_CM_exists_coord
import Theorems.hex_98.hex_e2.Thm_GlobalTheory_ClosedPts_exists_pull
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_19.hex_27.Thm_GlobalTheory_DatumCoord_exists_coord
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_DetLine_exists_pull
import Theorems.hex_4d.hex_3b.Thm_GlobalTheory_DetLine_isSection_of_chg
import Theorems.hex_c4.hex_40.Thm_GlobalTheory_EllipticHom_exists_coord
import Theorems.hex_64.hex_d6.Thm_GlobalTheory_EndAlg_exists_pull
import Theorems.hex_f2.hex_91.Thm_GlobalTheory_EquivDesc_exists_coord
import Theorems.hex_28.hex_88.Thm_GlobalTheory_Ex_Mono_exists_pull
import Theorems.hex_62.hex_ad.Thm_GlobalTheory_Ex_PhiOp_factor_comp
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_Ex_StepInh_exists_coord
import Theorems.hex_50.hex_83.Thm_GlobalTheory_FamInt_exists_pull
import Theorems.hex_8e.hex_d8.Thm_GlobalTheory_FamilyModel_exists_pull
import Theorems.hex_0c.hex_98.Thm_GlobalTheory_FrameGen_exists_pull
import Theorems.hex_34.hex_33.Thm_GlobalTheory_FramePull_exists_pull
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_Frames_NonzeroGenerates_exists_pull
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_GBasis_exists_pull
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_GenericFibreSections_exists_pull
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e0.hex_01.Thm_GlobalTheory_ModelJoin_exists_pull
import Theorems.hex_67.hex_ff.Thm_GlobalTheory_ModelSum_exists_pull
import Theorems.hex_b3.hex_b0.Thm_GlobalTheory_Models_Inhab_exists_pull
import Theorems.hex_03.hex_04.Thm_GlobalTheory_ModuliChart_exists_pull
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_NormGlue_exists_coord
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_NormMulUniv_exists_pull
import Theorems.hex_42.hex_e1.Thm_GlobalTheory_OneBasis_UnitTerm_exists_coord
import Theorems.hex_53.hex_5a.Thm_GlobalTheory_PELPeriod_exists_coord
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_73.hex_cf.Thm_GlobalTheory_PushInv_exists_pull
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_RigidSections_exists_pull
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_SS_OrdMono_exists_pull
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_04.hex_bc.Thm_GlobalTheory_SectionsDescent_exists_coord
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_e2.hex_e2.Thm_GlobalTheory_SiegelComparison_exists_pull
import Theorems.hex_63.hex_e1.Thm_GlobalTheory_SpreadSec_exists_pull
import Theorems.hex_8a.hex_d6.Thm_GlobalTheory_TorsionQk_exists_pull
import Theorems.hex_73.hex_7f.Thm_GlobalTheory_UT_EndBaseChange_exists_pull
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_21.hex_56.Thm_GlobalTheory_UnitSec_exists_pull
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_10.hex_34.Thm_GlobalTheory_ZH_SeriesAtPoint_exists_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_75.hex_d4.Thm_GlobalTheory_ZH_TwSec_exists_pull
import Theorems.hex_49.hex_ce.Thm_GlobalTheory_ZJ_Core_exists_coord
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam
  GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.FromGeneric
namespace GlobalTheory.DetLine.FromGeneric
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (l : Level H) (c : Coeff l) (S X : Scheme.{0}) (t : SAB H S) (π : X ⟶ S) (s : X ⟶ Sp c.F) (τ : E →+* ℂ) (p q : ℕ) (Y : Scheme.{0}) [IsIntegral Y] (io : Y ⟶ X) (V : Set X), IsOpenImmersion io → Set.range io = V → FrameCover t π s V (HermitianCompactForm.chi c τ) p q → ∀ (j₀ : c.F →+* Y.functionField) v₀ w₀ (δ : Y.functionField), IsFrame t π s V (HermitianCompactForm.chi c τ) j₀ (genPt Y ≫ io) v₀ w₀ → (∀ y : Y, UnitAtPt t π s V (HermitianCompactForm.chi c τ) io v₀ w₀ δ y) → ∃ σ : Rule t π p q, IsSection t π s V (HermitianCompactForm.chi c τ) σ ∧ NowhereZero t π s V (HermitianCompactForm.chi c τ) σ ∧ σ Y.functionField (genPt Y ≫ io) v₀ w₀ = δ := by
  intro E _ _ _ H l c S X t π s τ p q Y _ io V hio hV hcov j₀ v₀ w₀ δ h₀ hδ
  subst hV
  obtain ⟨f, hf, hu, h0⟩ := exists_coord (io := io) (Fr := Framed c t π s (Set.range io) τ p q)
    (pt := fun _ _ a => a.1) (d := fun _ _ _ _ => factor) (a₀ := ⟨_, v₀, w₀, j₀, h₀⟩) (δ := δ)
    (fun R _ a => a.2.2.2.choose_spec.2.1)
    (fun R R' _ _ g a => by
      obtain ⟨j, h⟩ := a.2.2.2
      obtain ⟨v, w, h', -⟩ := exists_pull g h rfl
      exact ⟨⟨_, v, w, _, h'⟩, rfl⟩)
    (fun R R' _ _ g a a' h => (factor_spec g a a' h).1) (fun _ _ _ _ _ _ => factor_comp) rfl
    (fun z hz => by
      obtain ⟨W, hW, j, v, w, hzW, h⟩ := hcov z hz
      refine ⟨Γ(X, W), inferInstance, ⟨_, v, w, j, h⟩, inferInstanceAs (IsOpenImmersion hW.fromSpec), ?_⟩
      rw [show Set.range _ = _ from hW.range_fromSpec]
      exact hzW)
    (fun y => by
      obtain ⟨j, v, w, M, N, u, h, hc, e⟩ := hδ y
      refine ⟨⟨_, v, w, j, h⟩, u, u.isUnit, rfl, (chg_isUnit h h₀ hc).1.mul_left_cancel ?_⟩
      rw [← e, (factor_spec _ ⟨_, v, w, j, h⟩ ⟨_, v₀, w₀, j₀, h₀⟩ hc.1).2 M N hc]
      ring)
  classical
  let σ : Rule t π p q := fun R _ x v w =>
    if h : ∃ j, IsFrame t π s (Set.range io) (HermitianCompactForm.chi c τ) j x v w then f R ⟨x, v, w, h⟩ else 0
  have hσ : ∀ (R : Type) [CommRing R] j x v w (h : IsFrame t π s (Set.range io) (HermitianCompactForm.chi c τ) j x v w),
      σ R x v w = f R ⟨x, v, w, j, h⟩ := fun R _ j x v w h => dif_pos ⟨j, h⟩
  refine ⟨σ, isSection_of_chg fun R R' _ _ g j j' x v w x' v' w' M N h h' hc => ?_, fun R _ j x v w h => ?_, ?_⟩
  · rw [hσ R j x v w h, hσ R' j' x' v' w' h', hf R R' g ⟨x, v, w, j, h⟩ ⟨x', v', w', j', h'⟩ hc.1,
      (factor_spec g ⟨x, v, w, j, h⟩ ⟨x', v', w', j', h'⟩ hc.1).2 M N hc]
    ring
  · rw [hσ R j x v w h]
    exact hu _ _
  · rw [hσ _ j₀ _ v₀ w₀ h₀]
    exact h0
end GlobalTheory.DetLine.FromGeneric
