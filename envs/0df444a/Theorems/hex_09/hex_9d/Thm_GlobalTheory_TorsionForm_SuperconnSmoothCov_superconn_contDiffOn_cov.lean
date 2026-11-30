-- Prove2me | Theorems.hex_09.hex_9d.Thm_GlobalTheory_TorsionForm_SuperconnSmoothCov_superconn_contDiffOn_cov
-- name    : GlobalTheory.TorsionForm.SuperconnSmoothCov.superconn_contDiffOn_cov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:26:50.362122+00:00
-- url     : https://prove2.me/theorems/099ded58-ab73-5a63-8e43-704eae4e17f2
-- title:
--   Superconn Smooth Cov: superconn cont Diff On cov
-- statement:
--   The Superconn Smooth Cov construction uses the superconn cont Diff On cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconnOfPeriod.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconnOfPeriod.lean#L10-L12

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_a7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriod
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.SuperconnSmoothCov

theorem GlobalTheory.TorsionForm.SuperconnSmoothCov.superconn_contDiffOn_cov : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) → ContDiffOn ℝ ∞ (superconn τ h β u s) (cov B g) := by sorry
