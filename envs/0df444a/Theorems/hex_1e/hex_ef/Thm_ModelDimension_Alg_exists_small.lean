-- Prove2me | Theorems.hex_1e.hex_ef.Thm_ModelDimension_Alg_exists_small
-- name    : ModelDimension.Alg.exists_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:29:34.935996+00:00
-- url     : https://prove2.me/theorems/1eefcdc8-e0a8-4ff1-9095-1b387d58ac82
-- title:
--   Alg: exists small
-- statement:
--   The Alg construction uses the exists small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EventuallyRoot.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EventuallyRoot.lean#L41-L53

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
variable {K : Type} [NormedField K]

theorem ModelDimension.Alg.exists_small {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {ι : Type} (S : Finset ι) (z : ι → K) :
    ∃ N : ℕ, π ^ N ≠ 0 ∧ ∀ k ∈ S, ‖π ^ N * z k‖ < 1 := by sorry
