-- Prove2me | solution 1 for GlobalTheory.ConstLat.CramerFrame.frameOn_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:58:53.125355+00:00
-- url     : https://prove2.me/submissions/2b6c7bd8-73f4-412f-bf42-ede35c4fa425

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_5f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularMinorNormsStatement
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorBoundsOnChartOpenStatement
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorComparisonStatement
import Definitions.hex_ce.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseRegularOfRegularStatement
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorBoundStatement
import Definitions.hex_d4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorEqualityStatement
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorLimitStatement
import Definitions.hex_f2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularTriangularBase
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_91.hex_99.Thm_GlobalTheory_T_chart_regular_minor_norms
import Theorems.hex_51.hex_dc.Thm_GlobalTheory_T_left_inverse_regular_of_regular
import Theorems.hex_ee.hex_55.Thm_GlobalTheory_T_minor_bounds_on_chart_open
import Theorems.hex_31.hex_95.Thm_GlobalTheory_T_triangular_chart_minor_bound
import Theorems.hex_04.hex_e6.Thm_GlobalTheory_T_triangular_chart_minor_comparison
import Theorems.hex_c2.hex_6f.Thm_GlobalTheory_T_triangular_chart_minor_equality
import Theorems.hex_eb.hex_ec.Thm_GlobalTheory_T_triangular_chart_minor_limit
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame
namespace GlobalTheory.ConstLat.CramerFrame
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F} {g : ℕ} (A : Fin g → Adl C Y) (p : ℕ), p.Prime →
    ∀ (V : Cover Y) (W : Y.X.Opens), genericPoint Y.X ∈ W → ∀ (U : V.X.Opens)
    (H : Matrix (Fin (g + g)) (Fin g) V.G.functionField) (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn),
    (∀ y, (T y).BlockTriangular id ∧ ∀ i, T y i i = (d y i : Y.Fn)) → LineBase V d A p → ChartReg V U H T →
    MinorNorm V W U H d T A p → ∀ x ∈ U, ¬ IsUnit (p : V.X.presheaf.stalk x) →
    ∃ (U' : V.X.Opens) (Um : Matrix (Fin (g + g)) (Fin g) V.X.functionField)
      (Lf : Matrix (Fin g) (Fin (g + g)) V.X.functionField) (c : Fin g → V.G.functionFieldˣ),
      U' ≤ U ∧ x ∈ U' ∧ FrameOn V W U' H d T A p Um Lf c := by
  intro F _ _ Y C g A p hp V W hW U H d T hT hLB hCR hMN x hxU hxp
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨U, 0, 0, fun i => i.elim0, le_rfl, hxU, Subsingleton.elim _ _, fun _ _ _ k => k.elim0,
      fun i => i.elim0, fun v hv e y hy z yt h1 h2 h3 => ⟨fun i => i.elim0, 0, fun i => i.elim0, fun i => i.elim0,
      Subsingleton.elim _ _⟩⟩
  obtain ⟨U₁, m, f, hm, hU₁, hx₁, hf, hft⟩ := GlobalTheory.T.chart_regular_minor_norms A p hp V W hW U H d T hT hLB hCR hMN x hxU hxp
  obtain ⟨U', σ, hU', hx', hnz, ha, hb⟩ := GlobalTheory.T.minor_bounds_on_chart_open V W p hp hW hg H d T hT U₁ m f hm hf hft x hx₁ hxp
  have hle : U' ≤ U := hU'.trans hU₁
  have hCR' : ChartReg V U' H T := fun z hz => hCR z (hle hz)
  have hMN' : MinorNorm V W U' H d T A p := fun v hv e y hy z yt h1 h2 h3 =>
    hMN v hv e y hy z yt h1 h2 (h3.trans (fun q hq => hle hq))
  obtain ⟨hdet, hreg⟩ := GlobalTheory.T.triangular_chart_minor_comparison V W p hp hW U' H d T σ hT hCR' hnz ha hb
  obtain ⟨hinv, hlreg⟩ := GlobalTheory.T.left_inverse_regular_of_regular (frameUm V H σ) (σ g) hdet
  refine ⟨U', frameUm V H σ, frameLf V H σ, frameC H σ, hle, hx', hinv, fun y hy hyp k l =>
    ⟨hreg y hy hyp k l, hlreg y (fun r k => hreg y hy hyp r k) l k⟩,
    GlobalTheory.T.triangular_chart_minor_bound V W p hp hW A U' H d T σ hT hCR' hnz ha hb hLB.1, fun v hv e y hy z yt h1 h2 h3 =>
    ⟨GlobalTheory.T.triangular_chart_minor_equality V W p hp hW A U' H d T σ hT hCR' hnz ha hb hLB.1 hMN' v hv e y hy z yt h1 h2 h3,
     GlobalTheory.T.triangular_chart_minor_limit V W p hp hW U' H d T σ hT hCR' hnz ha hb v hv e y hy z yt h1 h2 h3⟩⟩
end GlobalTheory.ConstLat.CramerFrame
