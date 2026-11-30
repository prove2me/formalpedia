-- Prove2me | Theorems.hex_31.hex_63.Thm_GlobalTheory_T_superconn_fibre_agreement
-- name    : GlobalTheory.T.superconn_fibre_agreement
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:56:25.376984+00:00
-- url     : https://prove2.me/theorems/3163b917-fd46-5acd-9186-2bf9f9827236
-- title:
--   T: superconn fibre agreement
-- statement:
--   The T construction uses the superconn fibre agreement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnFibreAgreementStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnFibreAgreementStatement.lean#L9-L10

import Mathlib
import Definitions.hex_83.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreement
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_2b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.superconn_fibre_agreement : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (s s' : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) → ContDiffOn ℝ ∞ s' (cov B g) → ∀ b ∈ B, (∀ z, s (b, z) = s' (b, z)) → ∀ z, superconn τ h β u (superconn τ h β u s) (b, z) = superconn τ h β u (superconn τ h β u s') (b, z) := by sorry
