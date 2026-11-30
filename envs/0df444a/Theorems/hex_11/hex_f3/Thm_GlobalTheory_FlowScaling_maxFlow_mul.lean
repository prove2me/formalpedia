-- Prove2me | Theorems.hex_11.hex_f3.Thm_GlobalTheory_FlowScaling_maxFlow_mul
-- name    : GlobalTheory.FlowScaling.maxFlow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T00:25:48.767242+00:00
-- url     : https://prove2.me/theorems/11f33044-87fa-4fe2-b0c9-3e96722a0bed
-- title:
--   Flow Scaling: max Flow mul
-- statement:
--   The Flow Scaling construction uses the max Flow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/MulFlowValLe.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/MulFlowValLe.lean#L76-L84

import Mathlib
import Definitions.hex_58.hex_f4.Def_Formalism_DropLevelBounds_Statement
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MulFlowValLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UnitaryBoundIntegral Formalism.IncomingBounds
open GlobalTheory GlobalTheory.FlowScaling
variable {l d : ℕ} [NeZero d]

theorem GlobalTheory.FlowScaling.maxFlow_mul (hl : 1 ≤ l) {c : ℝ} {D : ZMod d → ℝ} (hc : 0 ≤ c) (hD : ∀ a, 0 ≤ D a) :
    maxFlow l d (fun a => c * D a) = c * maxFlow l d D := by sorry
