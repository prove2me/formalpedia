-- Prove2me | Theorems.hex_23.hex_a7.Thm_Formalism_FX_LFunctionPartialSum_summable_norm_dterm
-- name    : Formalism.FX.LFunctionPartialSum.summable_norm_dterm
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:43:39.516247+00:00
-- url     : https://prove2.me/theorems/23a7de9f-0d00-438e-b74d-76535f2967f5
-- title:
--   LFunction Partial Sum: summable norm dterm
-- statement:
--   The LFunction Partial Sum construction uses the summable norm dterm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LFunctionBounds/LFunctionBoundsProofs/LFunctionEqGOfOneLt.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LFunctionBounds/LFunctionBoundsProofs/LFunctionEqGOfOneLt.lean#L121-L124

import Definitions.hex_58.hex_5a.Def_Formalism_LFunctionBounds_PositivityBound
import Definitions.hex_4e.hex_bb.Def_Formalism_LFunctionBounds_LFunctionBoundsProofs_LFunctionEqGOfOneLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
open Formalism Formalism.FX
open Formalism.FX.LFunctionPartialSum
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

theorem Formalism.FX.LFunctionPartialSum.summable_norm_dterm {B : ℝ} (hB : ∀ M, ‖Ap χ M‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n => ‖dterm χ s n‖) := by sorry
