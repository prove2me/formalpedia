-- Prove2me | solution 1 for GlobalTheory.Mum.SecMove.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:15:37.564102+00:00
-- url     : https://prove2.me/submissions/f4a65951-6906-41fb-9d05-7dbf73d8eee9

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_50.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitTransport
import Theorems.hex_f6.hex_79.Thm_GlobalTheory_Mum_SecMove_Intertwine_symm
import Theorems.hex_07.hex_2a.Thm_GlobalTheory_Mum_SecMove_mem_one
import Theorems.hex_cf.hex_57.Thm_GlobalTheory_Mum_SecMove_trF_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_FieldModel_HasModel_glue
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_GlueTwoLB_glue
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_KS_GlueDer_glue
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_SS_StalkDer_gm_res
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ab.hex_7c.Thm_GlobalTheory_SectionAut_mem_one
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_99.hex_94.Thm_GlobalTheory_UU_SymSec_glue
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_ce.hex_72.Thm_GlobalTheory_ZH_LocThetaConv_mem_one
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_9f.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_self
import Theorems.hex_bd.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open TopologicalSpace
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.SecMove
variable {X X' B : Scheme.{0}} {L : LB X} {L' : LB X'} {I : Type}
namespace GlobalTheory.Mum.SecMove
theorem _root_.solution (hL : L.IsLB) {a : B ⟶ X} {a' : B ⟶ X'} {pj : I → L.ι} {pk : I → L'.ι} {V : I → B.Opens}
    {u : ∀ i, Γ(B, V i)ˣ} (H : Intertwine L L' a a' pj pk V u) (cov : ∀ b, ∃ i, b ∈ V i)
    {T S : Scheme.{0}} (m : T ⟶ B) (k : T ⟶ S) {ψ : T ⟶ X} {ψ' : S ⟶ X'} (hψ : m ≫ a = ψ) (hψ' : m ≫ a' = k ≫ ψ')
    (N : ℕ) (s : SecK L' ψ' N) : ∃ t : SecK L ψ N, ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z) i, m (r z) ∈ V i →
      gs r z (LB.wchart L (fun _ : Fin 1 => ψ) (fun _ => pj i)) (t.f (fun _ => pj i)) =
        (gm (r ≫ m) z (V i) (u i) ^ N).val *
          gs (r ≫ k) z (LB.wchart L' (fun _ : Fin 1 => ψ') (fun _ => pk i)) (s.f (fun _ => pk i)) := by
  have m₁ : ∀ i (y : T), m y ∈ V i → y ∈ LB.wchart L (fun _ : Fin 1 => ψ) (fun _ => pj i) := fun i y hy => by
    rw [mem_one, ← hψ]; exact (H.1 i _ hy).1
  have m₂ : ∀ i (y : T), m y ∈ V i → k y ∈ LB.wchart L' (fun _ : Fin 1 => ψ') (fun _ => pk i) := fun i y hy => by
    rw [mem_one]
    have := (H.1 i _ hy).2
    rwa [show a' (m y) = ψ' (k y) from congrArg (fun q => q y) hψ'] at this
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z) i i', m (r z) ∈ V i → m (r z) ∈ V i' →
      (gm (r ≫ m) z (V i) (u i) ^ N).val *
          gs (r ≫ k) z (LB.wchart L' (fun _ : Fin 1 => ψ') (fun _ => pk i)) (s.f (fun _ => pk i)) =
      (trF (fun _ : Fin 1 => ψ) (fun _ => (N : ℤ)) r z (fun _ => pj i) (fun _ => pj i')).val *
        ((gm (r ≫ m) z (V i') (u i') ^ N).val *
          gs (r ≫ k) z (LB.wchart L' (fun _ : Fin 1 => ψ') (fun _ => pk i')) (s.f (fun _ => pk i'))) := by
    intro Z r z i i' hi hi'
    rw [sec_trans s (r ≫ k) z (m₂ i _ hi) (m₂ i' _ hi'), trF_one, trF_one, H.2 Z (r ≫ m) z i i' hi hi',
      Category.assoc, Category.assoc, Category.assoc, hψ, hψ', ← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul,
      ← Units.val_mul, ← mul_pow, ← mul_pow, mul_right_comm, inv_mul_cancel_right]
  have glue : ∀ p : Fin 1 → L.ι, ∃ t : Γ(T, LB.wchart L (fun _ : Fin 1 => ψ) p), ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z) i,
      r z ∈ LB.wchart L (fun _ : Fin 1 => ψ) p → m (r z) ∈ V i →
      gs r z _ t = (trF (fun _ : Fin 1 => ψ) (fun _ => (N : ℤ)) r z p (fun _ => pj i)).val *
        ((gm (r ≫ m) z (V i) (u i) ^ N).val *
          gs (r ≫ k) z (LB.wchart L' (fun _ : Fin 1 => ψ') (fun _ => pk i)) (s.f (fun _ => pk i))) := by
    intro p
    let W : I → T.Opens := fun i => LB.wchart L (fun _ : Fin 1 => ψ) p ⊓ m ⁻¹ᵁ V i
    have l₁ : ∀ i, W i ≤ LB.wchart L (fun _ : Fin 1 => ψ) p ⊓ LB.wchart L (fun _ : Fin 1 => ψ) (fun _ => pj i) :=
      fun i y hy => ⟨hy.1, m₁ i y hy.2⟩
    have l₂ : ∀ i, W i ≤ k ⁻¹ᵁ LB.wchart L' (fun _ : Fin 1 => ψ') (fun _ => pk i) := fun i y hy => m₂ i y hy.2
    obtain ⟨v, hv⟩ : ∃ v : ∀ i, Γ(T, W i), ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z) i, r z ∈ W i →
        gs r z (W i) (v i) = (trF (fun _ : Fin 1 => ψ) (fun _ => (N : ℤ)) r z p (fun _ => pj i)).val *
        ((gm (r ≫ m) z (V i) (u i) ^ N).val *
          gs (r ≫ k) z (LB.wchart L' (fun _ : Fin 1 => ψ') (fun _ => pk i)) (s.f (fun _ => pk i))) :=
      ⟨fun i => (res (l₁ i) ((LB.LinComb L (fun _ : Fin 1 => ψ) (fun _ => (N : ℤ))).g p (fun _ => pj i))).val *
          ((res (inf_le_right : W i ≤ m ⁻¹ᵁ V i) (pullU m _ (u i)) ^ N).val *
            (T.presheaf.map (homOfLE (l₂ i)).op).hom ((k.app _).hom (s.f (fun _ => pk i)))),
        fun Z r z i hz => (gs_mul r z _ hz _ _).trans (congrArg₂ (· * ·)
          ((gs_unit r z _ hz _).trans (congrArg Units.val ((gm_res r z _ hz _).trans
            (gm_linComb L _ _ r z _ _ (l₁ i hz).1 (l₁ i hz).2))))
          ((gs_mul r z _ hz _ _).trans (congrArg₂ (· * ·)
            ((gs_unit r z _ hz _).trans (congrArg Units.val ((map_pow _ _ _).trans (congrArg (· ^ N)
              ((gm_res r z _ hz _).trans (gm_pull r m z _ hz.2 _))))))
            ((gs_res r z (l₂ i) hz _).trans (gs_pull r k z _ (l₂ i hz) _)))))⟩
    obtain ⟨t, ht, -⟩ := T.sheaf.existsUnique_gluing' W (LB.wchart L (fun _ : Fin 1 => ψ) p)
      (fun q => homOfLE inf_le_left) (fun y hy => by
        obtain ⟨i, hi⟩ := cov (m y)
        exact Opens.mem_iSup.2 ⟨i, hy, hi⟩) v
      (fun q q' => fn_ext (V := W q ⊓ W q') fun y hy => by
        refine (gs_res (𝟙 T) y inf_le_left hy _).trans (Eq.trans ?_ (gs_res (𝟙 T) y inf_le_right hy _).symm)
        rw [hv _ _ y q hy.1, hv _ _ y q' hy.2, key _ (𝟙 T) y q q' hy.1.2 hy.2.2, ← _root_.mul_assoc, ← Units.val_mul,
          trF_trans hL _ _ (𝟙 T) y hy.1.1 (l₁ q hy.1).2 (l₁ q' hy.2).2])
    refine ⟨t, fun Z r z q h₁ h₂ => ?_⟩
    have hz : r z ∈ W q := ⟨h₁, h₂⟩
    exact (gs_res r z inf_le_left hz t).symm.trans ((congrArg (gs r z (W q)) (ht q)).trans (hv Z r z q hz))
  choose t ht using glue
  refine ⟨⟨t, fun j j' => fn_ext fun y hy => ?_⟩, fun Z r z i hi => ?_⟩
  · obtain ⟨i, hi⟩ := cov (m y)
    refine (gs_res (𝟙 T) y _ hy _).trans (Eq.trans ?_ ((gs_mul (𝟙 T) y _ hy _ _).trans (congrArg₂ (· * ·)
      ((gs_unit (𝟙 T) y _ hy _).trans (congrArg Units.val (gm_linComb L _ _ (𝟙 T) y j j' hy.1 hy.2)))
      (gs_res (𝟙 T) y _ hy _))).symm)
    refine (ht j _ (𝟙 T) y i hy.1 hi).trans (Eq.trans ?_ (congrArg _ (ht j' _ (𝟙 T) y i hy.2 hi)).symm)
    rw [← trF_trans hL _ _ (𝟙 T) y hy.1 hy.2 (m₁ i y hi), Units.val_mul, _root_.mul_assoc]; rfl
  · refine (ht _ Z r z i (m₁ i _ hi) hi).trans ?_
    rw [trF_self hL _ _ r z (m₁ i _ hi), Units.val_one, _root_.one_mul]
end GlobalTheory.Mum.SecMove
