-- Prove2me | solution 1 for GlobalTheory.EqHalf.Frame.exists_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T02:35:54.499316+00:00
-- url     : https://prove2.me/submissions/d8081fc1-3426-484e-bc78-936988f589cd

import Mathlib
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_c2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExistsStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatement
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocallyStatement
import Definitions.hex_b4.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjectiveStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_41.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivStdSymp
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_23.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartResult
import Definitions.hex_d6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFamily
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DlogValsOfBasis
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtLetter
import Definitions.hex_e5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverChartsHeight
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_7e.hex_8b.Thm_GlobalTheory_ConstLat_RelFlag_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_40.hex_cb.Thm_GlobalTheory_HalfGeo_chartSt_holds
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_2c.hex_fb.Thm_GlobalTheory_LocM_Thg_Sec_IsBasis_ne_zero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_70.hex_39.Thm_GlobalTheory_T_exists_affine_tangent_basis_locally
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open GlobalTheory.HalfGeo GlobalTheory.ConstLat
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.EqHalf GlobalTheory.EqHalf.Frame
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.EqHalf.Frame
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
    {t : SAB H X} {F : Type} [Field F] [NumberField F] {Y : Var F} {g N : ℕ} (V : Cover Y) (ρ' : V.X ⟶ X) (ρ : Y.X ⟶ X)
    (hρ : V.j ≫ ρ' = V.π ≫ ρ) {u₀ : Fin g → (Sp (DualNumber Y.Fn) ⟶ t.G.left)}
    {f : ∀ y : Y.X, Fin g → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left)} {d : Y.X → Fin g → Y.Fnˣ}
    (hf : IsFlagFrame t ρ u₀ f d)
    (P : ∀ (U : V.X.Opens) (_ : IsAffineOpen U) (k : ℕ), (Fin k → (Sp (DualNumber Γ(V.X, U)) ⟶ t.G.left)) →
      (Fin N → Fin k → Γ(V.X, U)) → Prop)
    (hD : ∀ (U : V.X.Opens) (hU : IsAffineOpen U) (k : ℕ) (e : Fin k → (Sp (DualNumber Γ(V.X, U)) ⟶ t.G.left)),
      IsTanBasis t (R := Γ(V.X, U)) (hU.fromSpec ≫ ρ') e → ∃ h : Fin N → Fin k → Γ(V.X, U), P U hU k e h) :
    ∃ (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn) (U : V.X → V.X.Opens) (hU : ∀ x, IsAffineOpen (U x)) (k : V.X → ℕ)
      (e : ∀ x, Fin (k x) → (Sp (DualNumber Γ(V.X, U x)) ⟶ t.G.left)) (h : ∀ x, Fin N → Fin (k x) → Γ(V.X, U x))
      (M : V.X → Matrix (Fin N) (Fin g) V.G.functionField),
      (∀ y, (T y).BlockTriangular id ∧ ∀ i, T y i i = (d y i : Y.Fn)) ∧ (∀ x, x ∈ U x) ∧
      (∀ x, IsTanBasis t ((hU x).fromSpec ≫ ρ') (e x)) ∧ (∀ x, P (U x) (hU x) (k x) (e x) (h x)) ∧
      ∀ x, ChartVal V ρ' f T (hU x) (e x) (h x) (M x) := by
  classical
  choose cf hc₁ hc₂ hc₃ using hf.tri
  let T : Y.X → Matrix (Fin g) (Fin g) Y.Fn := fun y => Matrix.of fun k i => cf y i k
  have hT (y : Y.X) : (T y).BlockTriangular id := fun k i h => hc₂ y i k h
  have hTu (y : Y.X) : IsUnit (T y).det := by
    rw [Matrix.det_of_isUpperTriangular (hT y), isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ h => (d y i).ne_zero ((hc₁ y i).symm.trans h)
  have hch : ∀ x : V.X, ∃ (U : V.X.Opens) (hU : IsAffineOpen U) (n : ℕ)
      (e : Fin n → (Sp (DualNumber Γ(V.X, U)) ⟶ t.G.left)) (h : Fin N → Fin n → Γ(V.X, U))
      (M : Matrix (Fin N) (Fin g) V.G.functionField),
      x ∈ U ∧ IsTanBasis t (hU.fromSpec ≫ ρ') e ∧ P U hU n e h ∧ ChartVal V ρ' f T hU e h M := by
    intro x
    obtain ⟨⟨U, hU⟩, n, e, hx, he⟩ := GlobalTheory.T.exists_affine_tangent_basis_locally E H X t V.X ρ' x
    obtain ⟨h, hh⟩ := hD U hU n e he
    obtain ⟨M, hM⟩ := chartSt_holds E H X t F Y V ρ' ρ hρ g u₀ f T hf.tan hTu hc₃ U hU n e he _ h
    exact ⟨U, hU, n, e, h, M, hx, he, hh, hM⟩
  choose U hU n e h M hx he hd hM using hch
  exact ⟨T, U, hU, n, e, h, M, fun y => ⟨hT y, hc₁ y⟩, hx, he, hd, hM⟩
end GlobalTheory.EqHalf.Frame
