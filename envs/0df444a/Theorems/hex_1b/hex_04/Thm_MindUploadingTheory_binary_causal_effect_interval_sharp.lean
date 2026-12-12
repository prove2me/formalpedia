-- Prove2me | Theorems.hex_1b.hex_04.Thm_MindUploadingTheory_binary_causal_effect_interval_sharp
-- name    : MindUploadingTheory.binary_causal_effect_interval_sharp
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:09:35.032624+00:00
-- url     : https://prove2.me/theorems/1b04de18-998c-50e5-a0a7-0ce7c81d20da
-- title:
--   Every average effect in the observational interval is attainable
-- statement:
--   The complete identified set of binary average treatment effects is exactly the interval determined by the observational table; every point is realized by a valid compatible law.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, selected explicit finite-model extension, 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The proposal specifies the exact hypotheses and does not claim to settle the broader biological question.

import Definitions.hex_60.hex_0d.Def_MUT_BinaryCausalModels
open scoped BigOperators

namespace MindUploadingTheory

theorem binary_causal_effect_interval_sharp (p : (Bool × Bool) → ℝ)
    (hp : IsFiniteLaw p) (r : ℝ) :
    (∃ q : (Bool × Bool × Bool) → ℝ,
      IsFiniteLaw q ∧ (∀ a y, causalObserved q a y = p (a,y)) ∧ causalATE q = r)
    ↔ -(p (false,true) + p (true,false)) ≤ r ∧
      r ≤ p (false,false) + p (true,true) := by sorry

end MindUploadingTheory
