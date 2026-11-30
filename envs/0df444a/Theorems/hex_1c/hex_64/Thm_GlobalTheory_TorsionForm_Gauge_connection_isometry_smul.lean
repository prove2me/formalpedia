-- Prove2me | Theorems.hex_1c.hex_64.Thm_GlobalTheory_TorsionForm_Gauge_connection_isometry_smul
-- name    : GlobalTheory.TorsionForm.Gauge.connection_isometry_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:25.511802+00:00
-- url     : https://prove2.me/theorems/1c642283-131a-43e3-9419-e440d624ea6b
-- title:
--   Gauge: connection isometry smul
-- statement:
--   The Gauge construction uses the connection isometry smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L88-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L88-L100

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

theorem GlobalTheory.TorsionForm.Gauge.connection_isometry_smul {n : ℕ} {B : Set E} {h h' : Pt E g → ℝ} {φ : Pt E g → ℂ} {P : Pt E g}
    {s : Pt E g → Ext (n + n + g)}
    (hB : IsOpen B) (hP : P ∈ cov B g) (hφ : DifferentiableAt ℂ φ P)
    (hφ0 : ∀ Q ∈ cov B g, φ Q ≠ 0) (hh0 : ∀ Q ∈ cov B g, 0 < h Q) (hh : DifferentiableAt ℝ h P)
    (hiso : IsIsometry B h h' φ) (hs : DifferentiableAt ℝ s P) (v : Pt E g) :
    pointDifference h' (fun Q => φ Q • s Q) P v = φ P • pointDifference h s P v := by sorry
