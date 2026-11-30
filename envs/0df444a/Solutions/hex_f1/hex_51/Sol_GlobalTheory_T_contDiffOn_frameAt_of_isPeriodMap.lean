-- Prove2me | solution 1 for GlobalTheory.T.contDiffOn_frameAt_of_isPeriodMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:24:35.798957+00:00
-- url     : https://prove2.me/submissions/b1a5033b-d7a6-4a14-b647-a3a6c466a82a

import Mathlib
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Theorems.hex_aa.hex_bb.Thm_GlobalTheory_TorsionForm_Gauge_contDiffOn_frameAt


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} (n : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ContDiffOn ℝ ∞ (fun b => frameAt n τ γ b) B := by
  first | exact @GlobalTheory.TorsionForm.Gauge.contDiffOn_frameAt | exact GlobalTheory.TorsionForm.Gauge.contDiffOn_frameAt | (intros; apply GlobalTheory.TorsionForm.Gauge.contDiffOn_frameAt <;> assumption)
end _root_.GlobalTheory.T
