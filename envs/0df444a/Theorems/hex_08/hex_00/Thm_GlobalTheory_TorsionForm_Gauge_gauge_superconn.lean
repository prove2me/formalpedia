-- Prove2me | Theorems.hex_08.hex_00.Thm_GlobalTheory_TorsionForm_Gauge_gauge_superconn
-- name    : GlobalTheory.TorsionForm.Gauge.gauge_superconn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:38:47.099926+00:00
-- url     : https://prove2.me/theorems/08005057-c30e-5f5b-9693-5e0c482840b2
-- title:
--   Gauge: gauge superconn
-- statement:
--   The Gauge construction uses the gauge superconn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureReframedMetricEq.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureReframedMetricEq.lean#L21-L31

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
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge

theorem GlobalTheory.TorsionForm.Gauge.gauge_superconn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (h : Pt E g → ℝ)
    (β : Fin n → E) (u : ℝ) (s : Pt E g → Ext (n + n + g))
    (hτ : IsPeriodMap B τ) (hτ' : IsPeriodMap B (fun b => moeb γ (τ b)))
    (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P)
    (hs : DifferentiableOn ℝ s (cov B g)) (P : Pt E g) (hP : P ∈ cov B g) :
    superconn τ (fun Q => h (reframe τ γ Q)) β u (gauge n τ γ s) P =
      frameAt n τ γ P.1 (superconn (fun b => moeb γ (τ b)) h β u s (reframe τ γ P)) := by sorry
