-- Prove2me | Theorems.hex_19.hex_64.Thm_MindUploadingTheory_binary_causal_effect_bounds
-- name    : MindUploadingTheory.binary_causal_effect_bounds
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:09:24.907183+00:00
-- url     : https://prove2.me/theorems/1964727f-ab01-5185-b767-453454ffcbf9
-- title:
--   Observed consistency bounds every compatible average effect
-- statement:
--   Every compatible binary potential-outcome law has its average effect in the stated interval, without random assignment, independence or monotonic response assumptions.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, selected explicit finite-model extension, 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The proposal specifies the exact hypotheses and does not claim to settle the broader biological question.

import Definitions.hex_60.hex_0d.Def_MUT_BinaryCausalModels
open scoped BigOperators

namespace MindUploadingTheory

theorem binary_causal_effect_bounds (p : (Bool × Bool) → ℝ)
    (q : (Bool × Bool × Bool) → ℝ)
    (hp : IsFiniteLaw p) (hq : IsFiniteLaw q)
    (hobs : ∀ a y, causalObserved q a y = p (a,y)) :
    -(p (false,true) + p (true,false)) ≤ causalATE q ∧
    causalATE q ≤ p (false,false) + p (true,true) := by sorry

end MindUploadingTheory
