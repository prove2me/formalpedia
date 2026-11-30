-- Prove2me | Theorems.hex_39.hex_b3.Thm_GlobalTheory_TorsionForm_Gauge_superconn_isometry_smul
-- name    : GlobalTheory.TorsionForm.Gauge.superconn_isometry_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:42.837926+00:00
-- url     : https://prove2.me/theorems/39b3b8c0-feaf-5adb-a1e3-d47af5a6024c
-- title:
--   Gauge: superconn isometry smul
-- statement:
--   The Gauge construction uses the superconn isometry smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L102-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L102-L117

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open Filter Topology Set
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.superconn_isometry_smul (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g n : ℕ)
    (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h h' : Pt E g → ℝ) (φ : Pt E g → ℂ)
    (β : Fin n → E) (u : ℝ) (s : Pt E g → Ext (n + n + g)) (P : Pt E g) (hB : IsOpen B)
    (hP : P ∈ cov B g) (hφd : DifferentiableOn ℂ φ (cov B g)) (hφ0 : ∀ Q ∈ cov B g, φ Q ≠ 0)
    (hh0 : ∀ Q ∈ cov B g, 0 < h Q) (hh : DifferentiableAt ℝ h P) (hiso : IsIsometry B h h' φ)
    (hs : DifferentiableAt ℝ s P) :
    superconn τ h' β u (fun Q => φ Q • s Q) P = φ P • superconn τ h β u s P := by sorry
