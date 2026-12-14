-- Prove2me | solution 1 for GlobalTheory.FamPull.secRel_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:31:57.451329+00:00
-- url     : https://prove2.me/submissions/fcbb6726-86b7-45f0-b99d-989cb020c4e6

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Theorems.hex_45.hex_26.Thm_GlobalTheory_FamPull_exists_up_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_c0.hex_f9.Thm_GlobalTheory_ArcPull_prod_delta_zero
import Theorems.hex_8d.hex_27.Thm_GlobalTheory_BoxFamily_prod_delta_zero
import Theorems.hex_8e.hex_e5.Thm_GlobalTheory_Cris_SqExt_val_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_e4.hex_9f.Thm_GlobalTheory_HolGen_val_pull
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_24.hex_b1.Thm_GlobalTheory_KS_InvHom_inv_hom
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_2b.hex_04.Thm_GlobalTheory_TranslMove_secRel_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5f.hex_b5.Thm_GlobalTheory_WeilExp_val_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_00.hex_9f.Thm_P2M_GlobalTheory_FamSpan_exists_good__4ec0b6819754
import Theorems.hex_93.hex_f0.Thm_P2M_GlobalTheory_RigidLinearisation_exists_good__42b2c5dc4024
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_23.hex_11.Thm_P2M_GlobalTheory_UT_CoefBasic_exists_good__0c0484e460d1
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
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FamPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open GlobalTheory.ArcPull
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {hD : IsPullDeg φ D D'} {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable {κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left} {κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left}
  (hκ : IsFibreIso hD κ κ')
include hκ
namespace GlobalTheory.FamPull
theorem _root_.solution (hF : Compat φ F) {k : ℕ} {α α₁ : D'.X} {β β₁ : D.X} (e : hD.xe α = β) (e₁ : hD.xe α₁ = β₁)
    {m' : TF (R := R') F ⟶ D'.P.A} {m : TF (R := R) F ⟶ D.P.A} (hm : m'.left ≫ proj hD = m.left)
    {tr' : DegPre.BF D' F ⟶ DegPre.BF D' F} {tr : DegPre.BF D F ⟶ DegPre.BF D F} (ht' : tr' = DegPre.trPt D' F m')
    (ht : tr = DegPre.trPt D F m) {s' s t' t} (hs : SecUp hD κ (k := k) (α := α) (β := β) s' s)
    (ht₁ : SecUp hD κ (k := k) (α := α₁) (β := β₁) t' t) {K K' : Type} [Fintype K] [Fintype K']
    {ψ : K → ((TF (R := R) F).left ⟶ D.P.A.left)} {ε : K → ℤ} {ψ' : K' → ((TF (R := R') F).left ⟶ D'.P.A.left)}
    {ε' : K' → ℤ} {v : LB.Gen (LB.LinComb D.P.L ψ ε)} {v' : LB.Gen (LB.LinComb D'.P.L ψ' ε')}
    (hv : ∀ (y : Sp F) J J', Good D.P.L y J → Good D'.P.L y J' → vS v y J =
      (om hD.w y J J' (cP D' _ α * m').left)⁻¹ * om hD.w y J J' (cP D' (TF (R := R') F) α).left * om hD.w y J J' m'.left *
        (om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left)⁻¹ *
        (om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left ^ k * (om hD.w y J J' m'.left ^ k)⁻¹) * vS v' y J')
    (H : ∀ u : LB.Gen (LB.LinComb D.P.L (Sum.elim (DegPre.famφ D F β₁) (fun i => tr.left ≫ DegPre.famφ D F β i))
        (DegPre.deltaε k)), u.IsGen → LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (DegPre.zF D F).left) v →
      GeneratorPullback.SecRel D.P.L _ _ t _ _ s tr.left _ _ u)
    (u' : LB.Gen (LB.LinComb D'.P.L (Sum.elim (DegPre.famφ D' F α₁) (fun i => tr'.left ≫ DegPre.famφ D' F α i))
      (DegPre.deltaε k))) (hu' : u'.IsGen)
    (hc : LB.Gen.Corr D'.P.L _ _ _ _ (LB.pullGen D'.P.L _ _ u' (DegPre.zF D' F).left) v') :
    GeneratorPullback.SecRel D'.P.L _ _ t' _ _ s' tr'.left _ _ u' := by
  subst e e₁ ht ht'
  obtain ⟨u, hu, vu₀⟩ := exists_up_gen ((isGen_iff _).1 hD.w_gen) D.P.isLB D'.P.isLB
    (Sum.elim (DegPre.famφ D' F α₁) (fun i => (DegPre.trPt D' F m').left ≫ DegPre.famφ D' F α i))
    (Sum.elim (DegPre.famφ D F (hD.xe α₁)) (fun i => (DegPre.trPt D F m).left ≫ DegPre.famφ D F (hD.xe α) i))
    (DegPre.deltaε k) κ' (by
      rintro (i | i)
      · show (κ' ≫ DegPre.famφ D' F α₁ i) ≫ _ = DegPre.famφ D F _ i
        rw [Category.assoc, hκ.fam, ← Category.assoc, hκ.inv_hom, Category.id_comp]
      · show (κ' ≫ (DegPre.trPt D' F m').left ≫ _) ≫ _ = (DegPre.trPt D F m).left ≫ _
        rw [Category.assoc, Category.assoc, hκ.fam, ← Category.assoc (DegPre.trPt D' F m').left, hκ.tr hm,
          ← Category.assoc, ← Category.assoc, hκ.inv_hom, Category.id_comp]) u' hu'
  have vu : ∀ (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D' F).left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
      val u (r ≫ κ) z J = (∏ i, om hD.w z J J' (r ≫ Sum.elim (DegPre.famφ D' F α₁)
        (fun i => (DegPre.trPt D' F m').left ≫ DegPre.famφ D' F α i) i) ^ DegPre.deltaε k i) * val u' r z J' := by
    intro Z r z J J' hJ hJ'
    have := vu₀ Z (r ≫ κ) z J J' hJ hJ'
    rwa [Category.assoc r κ κ', hκ.hom_inv, Category.comp_id] at this
  have R' := (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u).1 (H u hu (corr_of_val D.P.isLB fun y J hJ => by
    obtain ⟨J', hJ'⟩ := DegPull.exists_good' D'.P.isLB (Z := Sp F) y
    have a := vu _ (DegPre.zF D' F).left y J J' hJ hJ'
    rw [prod_delta_zero, hκ.zero hF] at a
    have b := (val_pull hJ' _ _ _).symm.trans (val_corr hJ' hc (𝟙 _))
    rw [val_pull hJ, Category.id_comp]
    exact a.trans ((congrArg _ ((congrArg (fun q => val u' q y J') (Category.id_comp _).symm).trans b)).trans
      (hv y J J' hJ hJ').symm)))
  refine (secRel_iff D'.P.isLB _ _ _ _ _ _ _ _ _ u').2 fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB y
  have a₁ := ht₁ _ (𝟙 _) y J J' hJ hJ'
  have a₂ := hs _ (𝟙 _ ≫ (DegPre.trPt D' F m').left) y J J' hJ hJ'
  have a₃ := (vu _ (𝟙 _) y J J' hJ hJ').trans (congrArg₂ (· * ·) (prod_sum₂ (K := Fin 4) (K' := Fin 4) _
    (c := ∏ i, om hD.w y J J' (𝟙 _ ≫ DegPre.famφ D' F α₁ i) ^ DegPre.famε k i) rfl
    (prod_neg (c := ∏ i, om hD.w y J J' ((𝟙 _ ≫ (DegPre.trPt D' F m').left) ≫ DegPre.famφ D' F α i) ^ DegPre.famε k i)
      _ _ (Finset.prod_congr rfl fun i _ => by rw [Category.assoc]; rfl))) rfl)
  rw [Category.assoc, hκ.tr hm, ← Category.assoc] at a₂
  have b := R' _ (𝟙 _ ≫ κ) y J hJ
  rw [a₁, a₂, a₃, Units.val_mul, Units.val_mul] at b
  have := Units.mul_inv (∏ i, om hD.w y J J' ((𝟙 _ ≫ (DegPre.trPt D' F m').left) ≫ DegPre.famφ D' F α i) ^ DegPre.famε k i)
  refine (Units.mul_right_inj (∏ i, om hD.w y J J' (𝟙 _ ≫ DegPre.famφ D' F α₁ i) ^ DegPre.famε k i)).1 ?_
  linear_combination b + ((∏ i, om hD.w y J J' (𝟙 _ ≫ DegPre.famφ D' F α₁ i) ^ DegPre.famε k i).val *
    sval s' (𝟙 _ ≫ (DegPre.trPt D' F m').left) y J' * (val u' (𝟙 _) y J').val) * this
end GlobalTheory.FamPull
