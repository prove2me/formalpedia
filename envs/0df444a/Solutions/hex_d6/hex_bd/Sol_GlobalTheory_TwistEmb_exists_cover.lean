-- Prove2me | solution 1 for GlobalTheory.TwistEmb.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:58:27.593108+00:00
-- url     : https://prove2.me/submissions/5a09e497-81f2-4f5f-bb10-50bfb82a37bc

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CocycleTrivialOnProjectiveCover
import Theorems.hex_7f.hex_db.Thm_P2M_GlobalTheory_TwistEmb_le_inf__89ea09a0c8fb
import Theorems.hex_f6.hex_35.Thm_GlobalTheory_TwistEmb_valR_frac_mul
import Theorems.hex_01.hex_b6.Thm_GlobalTheory_TwistEmb_exists_forms
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_78.hex_88.Thm_GlobalTheory_AffineThickening_Lifts_preimage_basicOpen
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_37.hex_43.Thm_GlobalTheory_ProjFrac_basicOpen_frac
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8b.hex_50.Thm_P2M_GlobalTheory_ZH_PowSec_le_inf__76c67c379445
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open GlobalTheory.Points GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.TwistEmb
private theorem valR_app_eq_valR_comp {A : Type} [CommRing A] {X Y : Scheme.{0}} (w : Sp A ⟶ X) (e : X ⟶ Y) (D : Y.Opens)
    (h : ⊤ ≤ w ⁻¹ᵁ (e ⁻¹ᵁ D)) (r : Γ(Y, D)) : valR w (e ⁻¹ᵁ D) ((e.app D).hom r) = valR (w ≫ e) D r := by
  have h' : ⊤ ≤ (w ≫ e) ⁻¹ᵁ D := h
  unfold valR
  rw [dif_pos h, dif_pos h']
  congr 1
end GlobalTheory.TwistEmb
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open GlobalTheory.Points GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TwistEmb
namespace GlobalTheory.TwistEmb
theorem _root_.solution {O : Type} [CommRing O] {X : Scheme.{0}} {s : X ⟶ Sp O} (hs : IsProjOver s)
    {J : Type} (U : J → X.Opens) (hU : ∀ x : X, ∃ j, x ∈ U j) :
    ∃ (m : ℕ) (V : Fin m → X.Opens) (σ : Fin m → J) (g : ∀ i i', Γ(X, V i ⊓ V i')ˣ) (t : ∀ i, Fin m → Γ(X, V i)),
      (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ U (σ i)) ∧ ⨆ i, V i = ⊤ ∧
      (∀ i i', X.basicOpen (t i i') = V i ⊓ V i') ∧ (∀ i, t i i = 1) ∧
      ∀ (k : Type) [Field k] (w : Sp k ⟶ X) i i' i₀, ⊤ ≤ w ⁻¹ᵁ V i → ⊤ ≤ w ⁻¹ᵁ V i' →
        valR w _ (t i i₀) = valR w _ (g i i').val * valR w _ (t i' i₀) := by
  obtain ⟨N, e, he, -⟩ := hs
  obtain ⟨m, d, F, σ, hd, hF, hle, hcov⟩ := exists_forms e U hU
  refine ⟨m, fun i => e ⁻¹ᵁ Proj.basicOpen (grading O N) (F i), σ,
    fun i i' => Units.map (e.app (Proj.basicOpen (grading O N) (F i) ⊓ Proj.basicOpen (grading O N) (F i'))).hom.toMonoidHom
      (fracUnit (grading O N) (Proj.basicOpen (grading O N) (F i) ⊓ Proj.basicOpen (grading O N) (F i')) (F i') (F i)
        (hF i') (hF i) inf_le_right inf_le_left),
    fun i i' => (e.app (Proj.basicOpen (grading O N) (F i))).hom
      (frac (grading O N) (Proj.basicOpen (grading O N) (F i)) (F i') (F i) (hF i') (hF i) le_rfl),
    fun i => ?_, hle, ?_, fun i i' => ?_, fun i => ?_, ?_⟩
  · have ha : IsAffineOpen (Proj.basicOpen (grading O N) (F i)) := by
      first
        | exact Proj.isAffineOpen_basicOpen (grading O N) (F i) (hF i) hd
        | exact Proj.isAffineOpen_basicOpen (grading O N) (F i) (f_deg := hF i) (hm := hd)
    exact ha.preimage e
  · exact eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (hcov x)
  · have h6 := Scheme.preimage_basicOpen e
      (frac (grading O N) (Proj.basicOpen (grading O N) (F i)) (F i') (F i) (hF i') (hF i) le_rfl)
    have h7 : (Proj (grading O N)).basicOpen
        (frac (grading O N) (Proj.basicOpen (grading O N) (F i)) (F i') (F i) (hF i') (hF i) le_rfl) =
        Proj.basicOpen (grading O N) (F i) ⊓ Proj.basicOpen (grading O N) (F i') := basicOpen_frac
    exact h6.symm.trans (congrArg (fun W : (PSpace O N).Opens => e ⁻¹ᵁ W) h7)
  · show (e.app (Proj.basicOpen (grading O N) (F i))).hom
      (frac (grading O N) (Proj.basicOpen (grading O N) (F i)) (F i) (F i) (hF i) (hF i) le_rfl) = 1
    rw [frac_self, map_one]
  · intro k _ w i i' i₀ hi hi'
    have hii' : ⊤ ≤ w ⁻¹ᵁ (e ⁻¹ᵁ (Proj.basicOpen (grading O N) (F i) ⊓ Proj.basicOpen (grading O N) (F i'))) :=
      GlobalTheory.TwistEmb.le_inf' w hi hi'
    have a1 := valR_app_eq_valR_comp w e (Proj.basicOpen (grading O N) (F i)) hi
      (frac (grading O N) (Proj.basicOpen (grading O N) (F i)) (F i₀) (F i) (hF i₀) (hF i) le_rfl)
    have a2 := valR_app_eq_valR_comp w e (Proj.basicOpen (grading O N) (F i) ⊓ Proj.basicOpen (grading O N) (F i')) hii'
      (frac (grading O N) (Proj.basicOpen (grading O N) (F i) ⊓ Proj.basicOpen (grading O N) (F i')) (F i') (F i)
        (hF i') (hF i) inf_le_left)
    have a3 := valR_app_eq_valR_comp w e (Proj.basicOpen (grading O N) (F i')) hi'
      (frac (grading O N) (Proj.basicOpen (grading O N) (F i')) (F i₀) (F i') (hF i₀) (hF i') le_rfl)
    have a4 := valR_frac_mul (grading O N) (w ≫ e) (U₁ := Proj.basicOpen (grading O N) (F i))
      (U₂ := Proj.basicOpen (grading O N) (F i) ⊓ Proj.basicOpen (grading O N) (F i'))
      (U₃ := Proj.basicOpen (grading O N) (F i')) (hF i₀) (hF i') (hF i) le_rfl inf_le_left le_rfl hi hii' hi'
    exact a1.trans (a4.trans (congrArg₂ (· * ·) a2.symm a3.symm))
end GlobalTheory.TwistEmb
