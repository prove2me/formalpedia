-- Prove2me | Theorems.hex_19.hex_c5.Thm_GlobalTheory_T_fderiv_det_eq_trace_adjugate
-- name    : GlobalTheory.T.fderiv_det_eq_trace_adjugate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:28.711232+00:00
-- url     : https://prove2.me/theorems/19c5a2b7-c4f6-5c1b-a816-7080b7826a41
-- title:
--   T: fderiv det eq trace adjugate
-- statement:
--   The T construction uses the fderiv det eq trace adjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivDetEqTraceAdjugateStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivDetEqTraceAdjugateStatement.lean#L9-L10

import Mathlib
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fderiv_det_eq_trace_adjugate : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (B : E → Matrix (Fin n) (Fin n) ℂ) (w : E), (∀ a b, DifferentiableAt ℝ (fun w' => B w' a b) w) → DifferentiableAt ℝ (fun w' => (B w').det) w ∧ ∀ ξ : E, fderiv ℝ (fun w' => (B w').det) w ξ = ((B w).adjugate * dMat B w ξ).trace := by sorry
