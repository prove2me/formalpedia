-- Prove2me | solution 1 for P2M_GlobalTheory_ChainDesc_MapAdd_map_sub__0f04b8d270f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:39:14.003316+00:00
-- url     : https://prove2.me/submissions/9685db34-2c17-42a8-a913-d013d45fadac

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditive
import Theorems.hex_ba.hex_74.Thm_GlobalTheory_ChainDesc_MapAdd_mv_add_matrix
import Theorems.hex_4a.hex_dc.Thm_GlobalTheory_ChainDesc_MapAdd_mv_neg_matrix
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.MapAdd
variable {p h o : ℕ} {A : Type} [CommRing A] {π : A} {γ : ℕ → A} {Lie Om : Type} [AddCommGroup Lie] [Module A Lie]
  [AddCommGroup Om] [Module A Om]
variable (D : RChain p A h o π γ Lie Om)
variable {D}
namespace GlobalTheory.ChainDesc.MapAdd
theorem _root_.solution {N N' : Matrix (Fin h) (Fin h) ℤ} {l l' : Lie → Lie} {m m' : Om → Om}
    (H : D.Map D (RingHom.id A) N l m) (H' : D.Map D (RingHom.id A) N' l' m') :
    D.Map D (RingHom.id A) (N - N') (fun y => l y - l' y) (fun w => m w - m' w) := by
  have hs : ∀ x : Fin h → A, mv (RingHom.id A) (N - N') x = mv (RingHom.id A) N x - mv (RingHom.id A) N' x := fun x => by
    rw [sub_eq_add_neg, mv_add_matrix, mv_neg_matrix, sub_eq_add_neg]
  have sp : ∀ n (x x' : D.L n), x'.1 = mv (RingHom.id A) (N - N') x.1 →
      x' = ⟨_, H.mem n _ x.2⟩ - ⟨_, H'.mem n _ x.2⟩ := fun n x x' e => Subtype.ext (e.trans (hs _))
  refine ⟨fun n x hx => ?_, fun y x x' e k => ?_, fun y x x' e k => ?_, fun n hn x x' y y' e e' k => ?_,
    fun n hn x x' y e k => ?_⟩
  · rw [hs]; exact sub_mem (H.mem n x hx) (H'.mem n x hx)
  · rw [sp _ _ _ e, map_sub, Submodule.Quotient.mk_sub, H.j y x ⟨_, H.mem _ _ x.2⟩ rfl k,
      H'.j y x ⟨_, H'.mem _ _ x.2⟩ rfl k]
  · rw [sp _ _ _ e, map_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, H.ρ y x ⟨_, H.mem _ _ x.2⟩ rfl k,
      H'.ρ y x ⟨_, H'.mem _ _ x.2⟩ rfl k]
  · rw [sp _ _ _ e, sp _ _ _ e', Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, map_sub,
      H.ψ n hn x ⟨_, H.mem _ _ x.2⟩ y ⟨_, H.mem _ _ y.2⟩ rfl rfl k,
      H'.ψ n hn x ⟨_, H'.mem _ _ x.2⟩ y ⟨_, H'.mem _ _ y.2⟩ rfl rfl k]
  · rw [sp _ _ _ e, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, map_sub,
      H.κ n hn x ⟨_, H.mem _ _ x.2⟩ y rfl k, H'.κ n hn x ⟨_, H'.mem _ _ x.2⟩ y rfl k]
end GlobalTheory.ChainDesc.MapAdd
