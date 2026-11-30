-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.curv_reframe_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:41:50.384919+00:00
-- url     : https://prove2.me/submissions/9d9ef04d-e93c-4cb1-bbde-7979617ea2c6

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_f6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompatStatement
import Definitions.hex_37.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarGaugeReframeCompatStatement
import Definitions.hex_7a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompatStatement
import Definitions.hex_2b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreementStatement
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriodStatement
import Definitions.hex_0d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframeStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_89.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureReframedMetricEq
import Theorems.hex_08.hex_00.Thm_GlobalTheory_TorsionForm_Gauge_gauge_superconn
import Theorems.hex_f1.hex_51.Thm_GlobalTheory_T_contDiffOn_frameAt_of_isPeriodMap
import Theorems.hex_d3.hex_16.Thm_GlobalTheory_T_contDiffOn_reframe
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_contDiffOn_superconn_of_period
import Theorems.hex_31.hex_63.Thm_GlobalTheory_T_superconn_fibre_agreement
import Theorems.hex_0d.hex_32.Thm_GlobalTheory_TorsionForm_Pullback_superconn_congr
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_ca.hex_d9.Thm_GlobalTheory_TorsionForm_superconn_congr
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (h : Pt E g → ℝ)
    (β : Fin n → E) (b : E) (u : ℝ) (f : (Fin g → ℂ) → Ext (n + n + g))
    (hτ : IsPeriodMap B τ) (hτ' : IsPeriodMap B (fun b => moeb γ (τ b)))
    (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P) (hb : b ∈ B)
    (hf : ContDiff ℝ ∞ f) (z : Fin g → ℂ) :
    curv τ (fun P => h (reframe τ γ P)) β b u
        (fun y => frameMap n (den γ (τ b)) (f (y ᵥ* (den γ (τ b))⁻¹))) z =
      frameMap n (den γ (τ b)) (curv (fun b => moeb γ (τ b)) h β b u f (z ᵥ* (den γ (τ b))⁻¹)) := by
  have hcov : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hR := GlobalTheory.T.contDiffOn_reframe B τ γ hτ hτ'
  have hmaps : MapsTo (reframe τ γ) (cov B g) (cov B g) := fun P hP => ⟨hP.1, trivial⟩
  have hh₁ : ContDiffOn ℝ ∞ (fun P => h (reframe τ γ P)) (cov B g) := hh.comp hR hmaps
  have hpos₁ : ∀ P ∈ cov B g, 0 < h (reframe τ γ P) := fun P hP => hpos _ (hmaps hP)
  have hc₁ : ContDiffOn ℝ ∞ (fun P : Pt E g => f P.2) (cov B g) := (hf.comp contDiff_snd).contDiffOn
  have hΨ : ContDiffOn ℝ ∞ (gauge n τ γ (fun P : Pt E g => f P.2)) (cov B g) := by
    have hF : ContDiffOn ℝ ∞ (fun P : Pt E g => frameAt n τ γ P.1) (cov B g) :=
      (GlobalTheory.T.contDiffOn_frameAt_of_isPeriodMap n B τ γ hτ hτ').comp contDiffOn_fst (fun (P : Pt E g) (hP : P ∈ cov B g) => hP.1)
    have hF' : ContDiffOn ℝ ∞ (fun P : Pt E g => (frameAt n τ γ P.1).restrictScalars ℝ) (cov B g) :=
      (ContinuousLinearMap.restrictScalarsL ℂ (Ext (n + n + g)) (Ext (n + n + g)) ℝ ℝ).contDiff.comp_contDiffOn hF
    exact hF'.clm_apply (hc₁.comp hR hmaps)
  have hlin : ContDiff ℝ ∞ (fun y : Fin g → ℂ => y ᵥ* (den γ (τ b))⁻¹) :=
    ((Matrix.vecMulLinear (den γ (τ b))⁻¹).restrictScalars ℝ).toContinuousLinearMap.contDiff
  have hc : ContDiffOn ℝ ∞ (fun P : Pt E g => frameMap n (den γ (τ b)) (f (P.2 ᵥ* (den γ (τ b))⁻¹))) (cov B g) :=
    (((frameMap n (den γ (τ b))).restrictScalars ℝ).contDiff.comp (hf.comp (hlin.comp contDiff_snd))).contDiffOn
  have hB := GlobalTheory.T.superconn_fibre_agreement B τ (fun P => h (reframe τ γ P)) β u _ _ hτ hh₁ hpos₁ hc hΨ b hb (fun z => rfl) z
  unfold curv
  rw [hB]
  have hev : superconn τ (fun P => h (reframe τ γ P)) β u (gauge n τ γ (fun P : Pt E g => f P.2)) =ᶠ[𝓝 (b, z)]
      gauge n τ γ (superconn (fun b => moeb γ (τ b)) h β u (fun P : Pt E g => f P.2)) := by
    filter_upwards [hcov.mem_nhds (show (b, z) ∈ cov B g from ⟨hb, trivial⟩)] with Q hQ
    exact gauge_superconn B τ γ h β u _ hτ hτ' hh hpos (hc₁.differentiableOn (by simp)) Q hQ
  rw [Pullback.superconn_congr τ _ β u hev]
  rw [gauge_superconn B τ γ h β u _ hτ hτ' hh hpos ((GlobalTheory.T.contDiffOn_superconn_of_period B _ h β u _ hτ' hh hpos hc₁).differentiableOn (by simp)) (b, z) ⟨hb, trivial⟩]
  rfl
end GlobalTheory.TorsionForm.Gauge
