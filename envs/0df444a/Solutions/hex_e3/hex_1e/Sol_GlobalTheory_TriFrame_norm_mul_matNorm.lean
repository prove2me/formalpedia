-- Prove2me | solution 1 for GlobalTheory.TriFrame.norm_mul_matNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:22:50.451183+00:00
-- url     : https://prove2.me/submissions/aaea5295-2de2-4a76-bcdf-e347bdf5947e

import Mathlib
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivSymmPair
import Definitions.hex_41.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralityFromCompletePointsStatement
import Definitions.hex_6a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowNormPosOfUnitStatement
import Definitions.hex_e1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularMatrixChainPointsStatement
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularReversedChainPointsStatement
import Definitions.hex_5b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistPullback
import Theorems.hex_12.hex_8a.Thm_GlobalTheory_TriFrame_isUnit_coef
import Theorems.hex_62.hex_70.Thm_GlobalTheory_TriFrame_grNorm_eq_matNorm
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_45.hex_cd.Thm_GlobalTheory_FlagChain_Same_refl
import Theorems.hex_54.hex_f0.Thm_GlobalTheory_FlagLocal_Same_refl
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_3b.hex_d3.Thm_GlobalTheory_ModelPt_exists_ptC
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_e5.hex_21.Thm_GlobalTheory_SameForm_refl
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_41.hex_a0.Thm_GlobalTheory_ShFam_Pad_GenId_val_ne_zero
import Theorems.hex_c2.hex_6b.Thm_GlobalTheory_ShFam_Pad_Guard_SameFlags_refl
import Theorems.hex_52.hex_70.Thm_GlobalTheory_ShFam_Pad_Pull_chart_frame
import Theorems.hex_2b.hex_ac.Thm_GlobalTheory_ShFam_Pad_Pull_exists_fromSpec
import Theorems.hex_de.hex_26.Thm_GlobalTheory_ShFam_Pad_Pull_range_opn
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e2.hex_ae.Thm_GlobalTheory_T_matrix_row_norm_pos_of_unit
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_57.hex_7a.Thm_GlobalTheory_ThetaDictCompare_SameVal_refl
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_3f.hex_28.Thm_GlobalTheory_ZH_Regular_val_ne_zero
import Theorems.hex_c2.hex_79.Thm_GlobalTheory_ZH_TestMap_exists_ptC
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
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
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.VB GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Pull GlobalTheory.FieldPtGlue GlobalTheory.ChainPts
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TriFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
  {i₀ : Idx H p} (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) {Z : LocM.Mdl Y i₀}
include hp hW
namespace GlobalTheory.TriFrame
theorem _root_.solution {X : Scheme.{0}} {h : X ⟶ Z.X} {r : ℕ} {x : Fin r → Letter Dw} {d b : Bool} {F : X.Modules}
    {s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)} (hF : IsLat Z h x d b F s)
    {st : Fin r → ((E →+* ℂ) × ℕ) ⊕ ℕ} (M : ∀ i, LineModel Z b (st i) (x i)) (σ : Fin r ≃ Fin r)
    (hN : StepNorms Dw p (fun i => st (σ i)) fun i => x (σ i)) (a : Fin Z.m) {V : X.Opens} {e : Fin r → Γ(F, V)}
    (he : VB.IsFrame e) (C : SCF p) (w : Sp ↥(intO ↥C.S) ⟶ X) (hV : ⊤ ≤ w ⁻¹ᵁ V)
    (ha : ⊤ ≤ (spMap (intO ↥C.S).subtype ≫ w) ⁻¹ᵁ (h ⁻¹ᵁ (Z.U a).1)) (i : Fin r) (k : Fin (M (σ i)).L.n)
    (hk : V ≤ h ⁻¹ᵁ (M (σ i)).L.U k) :
    ‖valF ((spMap (intO ↥C.S).subtype ≫ w) ≫ h) _ ((M (σ i)).r a k).val‖ *
      matNorm (((Matrix.of (coef d he (hF.frame a))).map (valF (spMap (intO ↥C.S).subtype ≫ w) _)).submatrix id σ) i = 1 := by
  obtain ⟨φ, hφ⟩ := exists_fromSpec (Z.U a).2 (spMap (intO ↥C.S).subtype ≫ w ≫ h) ha
  replace hφ : spMap φ ≫ Z.chart a = spMap (intO ↥C.S).subtype ≫ w ≫ h := hφ
  obtain ⟨Q, hQ⟩ := ModelPt.exists_ptC E H Dw Xo p W Y i₀ hp hW Z C (w ≫ h) (range_opn Z hφ)
  let y : Z.Pt := ⟨C, Q, w ≫ h, hQ⟩
  have hV' : ⊤ ≤ (spMap (intO ↥C.S).subtype ≫ w) ⁻¹ᵁ V := fun q _ => hV (Set.mem_univ (spMap (intO ↥C.S).subtype q))
  have n := (M (σ i)).norm y a k φ hφ fun q hq => hk (hV hq)
  rw [hN _ _ _ _ _ b i, grNorm_eq_matNorm (u := fun i => (Z.fr a).bc φ (x i).1 (x i).2)
    (N := (Matrix.of (coef d he (hF.frame a))).map (valF (spMap (intO ↥C.S).subtype ≫ w) _))
    (fun i => ((chart_frame Z (w := y.gen) hφ).1 _ _).1) (hF.norm y w rfl a φ hφ V e he hV) σ i] at n
  have pos := GlobalTheory.T.matrix_row_norm_pos_of_unit _ r _ ((Matrix.isUnit_submatrix_equiv (Equiv.refl _) σ).2
    (isUnit_coef d he (hF.frame a) (w := spMap (intO ↥C.S).subtype ≫ w) fun q hq => ⟨hV' hq, ha hq⟩)) i
  rw [Equiv.coe_refl] at pos
  have r0 := norm_pos_iff.2 (GenId.val_ne_zero (M (σ i)) (w := y.gen) (a := a) (i := k) ha fun q hq => hk (hV' hq))
  rw [← Real.log_mul r0.ne' pos.ne', Real.log_eq_zero] at n
  rw [Category.assoc]
  exact (n.resolve_left (mul_pos r0 pos).ne').resolve_right (by linarith [mul_pos r0 pos])
end GlobalTheory.TriFrame
