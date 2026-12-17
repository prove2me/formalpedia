-- Prove2me | solution 1 for UpperTheory.valuation_regular_function_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:50:12.268297+00:00
-- url     : https://prove2.me/submissions/8341e105-4a9c-405c-bcea-bf2167d66955

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointClosureExtension
import Definitions.hex_af.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationRegularFunctionAtPoint
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_5d.hex_ad.Thm_GlobalTheory_HtGen_IntPt_top_le_of_closedPoint
import Theorems.hex_58.hex_f0.Thm_GlobalTheory_HtGen_IntPt_w_eq_one_iff
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_6c.hex_b4.Thm_GlobalTheory_SmallInduced_valAt_fnOf
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_e8.hex_4f.Thm_GlobalTheory_TrueGeo_OfModel_eval_pull
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_TrueGeo_OfModel_valAt_fnOf
import Theorems.hex_3d.hex_ed.Thm_GlobalTheory_TrueGeo_RegCrit_isUnit_eval_iff
import Theorems.hex_6f.hex_b9.Thm_GlobalTheory_TrueGeo_Res_valAt_fnOf
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_12.hex_99.Thm_GlobalTheory_ZH_PowSec_Reg_mem_O
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
namespace UpperTheory
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (v : HeightOneSpectrum (𝓞 F)) (e : TrueGeo.Ext v) (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), spMap e.O.subtype ≫ yt = z ≫ V.j → ∀ g : V.X.functionField, RegAt (yt (IsLocalRing.closedPoint e.O)) g → RegAt (below (z ≫ V.j)) g ∧ e.w (TrueGeo.valAt (z ≫ V.j) g) ≤ 1 ∧ (e.w (TrueGeo.valAt (z ≫ V.j) g) = 1 ↔ UnitAt (yt (IsLocalRing.closedPoint e.O)) g) := by
  intro F _ _ Y V v e z yt hy g hg
  obtain ⟨W₀, hW₀, s, hs⟩ := hg.exists_fnOf
  have ht : ⊤ ≤ yt ⁻¹ᵁ W₀ := GlobalTheory.HtGen.IntPt.top_le_of_closedPoint yt hW₀
  have hb : below (z ≫ V.j) ∈ W₀ := by
    change (z ≫ V.j) (IsLocalRing.closedPoint (AlgebraicClosure F)) ∈ W₀
    rw [← hy]
    exact ht trivial
  have ht' : ⊤ ≤ (z ≫ V.j) ⁻¹ᵁ W₀ := fun p _ => by
    change (z ≫ V.j) p ∈ W₀
    rw [← hy]
    exact ht (x := spMap e.O.subtype p) trivial
  have hev := OfModel.eval_pull e.O.subtype (𝟙 V.X) (z ≫ V.j) yt
    (hy.trans (Category.comp_id _).symm) (U := W₀) (W := W₀) le_rfl ht' ht s
  have hid : ((𝟙 V.X : V.X ⟶ V.X).appLE W₀ W₀ le_rfl).hom s = s := by
    have : (𝟙 V.X : V.X ⟶ V.X).appLE W₀ W₀ le_rfl = 𝟙 _ :=
      (Category.id_comp _).trans (V.X.presheaf.map_id _)
    rw [this]
    rfl
  rw [hid] at hev
  refine ⟨hs ▸ regAt_fnOf hb _ s, ?_, ?_⟩
  · rw [← hs, OfModel.valAt_fnOf _ hb ht', hev]
    exact (e.mem_O _).1 (Subtype.property _)
  · rw [← hs, OfModel.valAt_fnOf _ hb ht', hev, unitAt_fnOf_iff hW₀, ← RegCrit.isUnit_eval_iff yt ht s]
    exact GlobalTheory.HtGen.IntPt.w_eq_one_iff e _
end UpperTheory
