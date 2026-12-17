-- Prove2me | solution 1 for GlobalTheory.FrameGlue.exists_hom_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:29.495861+00:00
-- url     : https://prove2.me/submissions/d1ecdc84-7faa-43f3-9e62-0528dcded45d

import Mathlib
import Definitions.hex_da.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordMat
import Definitions.hex_31.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMorphismOfCompatibleFrames
import Theorems.hex_f4.hex_18.Thm_GlobalTheory_FrameGlue_locMap_frame
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_FrameGlue_res_res
import Theorems.hex_9e.hex_96.Thm_GlobalTheory_FrameGlue_res_smul
import Theorems.hex_75.hex_49.Thm_GlobalTheory_FrameGlue_res_self
import Theorems.hex_18.hex_44.Thm_GlobalTheory_FrameGlue_res_locMap
import Theorems.hex_1b.hex_07.Thm_GlobalTheory_FrameGlue_locMap_eq
import Theorems.hex_fb.hex_ff.Thm_Formalism_HC_Der_res_smul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_res_res
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c2.hex_94.Thm_GlobalTheory_Algebraise_res_res
import Theorems.hex_2a.hex_5b.Thm_GlobalTheory_AmpleNear_res_res
import Theorems.hex_03.hex_24.Thm_GlobalTheory_CharTransport_locMap_eq
import Theorems.hex_d8.hex_aa.Thm_GlobalTheory_ConstThickening_res_res
import Theorems.hex_e6.hex_52.Thm_GlobalTheory_EpsCocycle_res_res
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_84.hex_43.Thm_GlobalTheory_FinAffineCharts_res_res
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_3f.hex_21.Thm_GlobalTheory_GenScheme_res_res
import Theorems.hex_aa.hex_41.Thm_GlobalTheory_GenScheme_res_self
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_4c.hex_e7.Thm_GlobalTheory_KS_Exist_res_res
import Theorems.hex_19.hex_89.Thm_GlobalTheory_KS_GlueDer_res_res
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_05.hex_e9.Thm_GlobalTheory_LocDerExt_res_res
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_86.hex_da.Thm_GlobalTheory_PrimeSection_res_res
import Theorems.hex_71.hex_9c.Thm_GlobalTheory_PrimeSection_res_self
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_7c.hex_2b.Thm_GlobalTheory_QCoh_res_self
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_SS_HtForm_res_res
import Theorems.hex_ec.hex_7b.Thm_GlobalTheory_SS_HtForm_res_self
import Theorems.hex_ed.hex_35.Thm_GlobalTheory_SameZeroScheme_res_res
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_c2.hex_0a.Thm_GlobalTheory_SqZero_res_res
import Theorems.hex_55.hex_be.Thm_GlobalTheory_ZH_GlueTheta_res_res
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_a6.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_res
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameGlue
variable {X : Scheme.{0}} {M M' : X.Modules} {r : ℕ}
namespace GlobalTheory.FrameGlue
theorem _root_.solution : ∀ (X : Scheme.{0}) (M M' : X.Modules) (r : ℕ) (ι : Type) (U : ι → X.Opens), (∀ x : X, ∃ i, x ∈ U i) →
    ∀ (f : ∀ i, Fin r → Γ(M, U i)) (hf : ∀ i, VB.IsFrame (f i)) (φ : ∀ i, Fin r → Γ(M', U i)),
    (∀ i j a, Twist.resM M' (inf_le_right : U i ⊓ U j ≤ U j) (φ j a) =
      ∑ b, trCo (hf i) (f j) b a • Twist.resM M' (inf_le_left : U i ⊓ U j ≤ U i) (φ i b)) →
    ∃ g : M ⟶ M', ∀ i a, g.app (U i) (f i a) = φ i a := by
  intro X M M' r ι U hU f hf φ H
  have hc (V : X.Opens) : V ≤ ⨆ i, V ⊓ U i := fun x hx => by
    obtain ⟨i, hi⟩ := hU x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hx, hi⟩
  have ex (V : X.Opens) (s : Γ(M, V)) : ∃ t : Γ(M', V), ∀ (i : ι) (W : X.Opens) (hV : W ≤ V) (hi : W ≤ U i),
      Twist.resM M' hV t = locMap (hf i) (φ i) hi (Twist.resM M hV s) := by
    obtain ⟨t, ht⟩ := LB.exists_modSec_of_cover (F := M') (fun i => V ⊓ U i) (fun _ => inf_le_left) (hc V)
      (fun i => locMap (hf i) (φ i) inf_le_right (Twist.resM M inf_le_left s)) fun i j => by
        change Twist.resM M' _ _ = Twist.resM M' _ _
        rw [res_locMap, res_locMap, res_res, res_res, locMap_eq (hf i) (φ i) (hf j) (φ j) (H i j)]
    refine ⟨t, fun i W hV hi => ?_⟩
    have := congrArg (Twist.resM M' (le_inf hV hi)) (ht i)
    rw [res_locMap, res_res, res_res] at this
    exact this
  choose t ht using ex
  have ext (V : X.Opens) (a b : Γ(M', V))
      (h : ∀ i, Twist.resM M' (inf_le_left : V ⊓ U i ≤ V) a = Twist.resM M' (inf_le_left : V ⊓ U i ≤ V) b) :
      a = b :=
    LB.modSec_ext_of_cover (fun i => V ⊓ U i) (fun _ => inf_le_left) (hc V) h
  refine ⟨LB.homOfLinear (fun V =>
    { toFun := t V
      map_add' := fun s s' => ext V _ _ fun i => by
        rw [map_add, ht V _ i _ _ inf_le_right, ht V _ i _ _ inf_le_right, ht V _ i _ _ inf_le_right,
          map_add, map_add]
      map_smul' := fun c s => ext V _ _ fun i => by
        rw [RingHom.id_apply, res_smul, ht V _ i _ _ inf_le_right, ht V _ i _ _ inf_le_right,
          res_smul, map_smul] }) (fun {V W} h s => ext W _ _ fun i => ?_), fun i a => ?_⟩
  · change Twist.resM M' _ (t W (Twist.resM M h s)) = Twist.resM M' _ (Twist.resM M' h (t V s))
    rw [res_res, ht W _ i _ _ inf_le_right, ht V _ i _ _ inf_le_right, res_res]
  · have := ht (U i) (f i a) i (U i) le_rfl le_rfl
    rw [locMap_frame, res_self, res_self] at this
    exact this
end GlobalTheory.FrameGlue
