-- Prove2me | solution 1 for GlobalTheory.LocM.StepMono.inStep_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:39:31.032487+00:00
-- url     : https://prove2.me/submissions/fa2fb5c0-ca72-47c9-b39f-eb4cd77428ec

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsOfMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_5f.hex_e4.Thm_GlobalTheory_LocM_CommonMod_exists_lift_chart
import Theorems.hex_d1.hex_ce.Thm_GlobalTheory_LocM_CommonMod_flagAt_push
import Theorems.hex_b2.hex_d7.Thm_GlobalTheory_LocM_MapComp_isTrans_comp
import Theorems.hex_99.hex_28.Thm_GlobalTheory_LocM_MapComp_range_subset_opn
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_17.hex_bf.Thm_GlobalTheory_TransUniq_trans_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.LocM.MapComp
open GlobalTheory.LocM.CommonMod
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepMono
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.LocM.StepMono
theorem _root_.solution {Z' Z B : Mdl Y i₀} {f : Z'.X ⟶ Z.X} {g : Z.X ⟶ B.X} (hf : IsMap Z' Z f) (hg : IsMap Z B g)
    {σ : E →+* ℂ} {r : ℕ} {k : Type} [Field k] {w : Sp k ⟶ Z'.X} {v : Sp (DualNumber k) ⟶ B.t.G.left}
    (h : InStep Z' B σ r w v) : InStep Z B σ r (w ≫ f) v := by
  obtain ⟨τ, mu, u, i, t, fu, hi, hv⟩ := h
  obtain ⟨τ₁, mu₁, u₁, t₁, e₁, fu₁, fu₁'⟩ := hf.2 k w (range_subset_opn Z' fu)
  have f₂ := flagAt_push hf.1.2.2 mu₁ e₁ fu₁ fu fu₁'
  obtain ⟨τ₂, mu₂, -, t₂, -⟩ := hg.2 k (w ≫ f) (range_subset_opn Z f₂)
  obtain ⟨mu', hmu'⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ mu₂ mu₁
  have t' := isTrans_comp hg.1.1 hf.1.1 t₂ t₁ mu' hmu'
  obtain ⟨-, hmu⟩ := TransUniq.trans_unique E H Dw Xo p W Y _ _ _ _ mu mu' (hg.1.2.1.trans hf.1.2.1) t t'
  obtain ⟨a, φ, ha, gu, -⟩ := fu
  obtain ⟨y, hy, -⟩ := exists_lift_chart Z' ha
  refine ⟨τ₂, mu₂, _, i, t₂, f₂, hi, hv.trans ?_⟩
  rw [hmu k y _ _ _ (by rw [hy]; exact (gu.1 σ i).1.1), hmu', Category.assoc]
end GlobalTheory.LocM.StepMono
