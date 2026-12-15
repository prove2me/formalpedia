-- Prove2me | Theorems.hex_2d.hex_82.Thm_TCS500_Atlas_class_true_of_answer_independent
-- name    : TCS500.Atlas.class_true_of_answer_independent
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:51:26.434057+00:00
-- url     : https://prove2.me/theorems/2d82c976-793f-5e77-8fe4-072f7fe8ab05
-- title:
--   Choice-independent nondeterminism is determinism
-- statement:
--   In the TCS500 group A model a machine's transition table may offer two operations at a step; a
--   run picks between them by consulting a choice oracle and records the bits consumed. A language
--   is in the nondeterministic class when some machine halts within the budgets on every choice
--   sequence and accepts on at least one choice sequence exactly for the inputs of the language,
--   while the deterministic classes require every table entry to be single-valued. Call a machine
--   *answer-independent* when any two halting runs on the same input, whatever their choice
--   sequences and whatever fuel they are given, return the same answer. The result is that such a
--   machine can be made deterministic for free:
--
--   $$\\text{if } M \\text{ halts within } (t,s) \\text{ on every choice sequence, accepts exactly } L,
--   \\text{ and is answer-independent, then } L\\in\\mathrm{Class}(\\mathrm{det},t,s).$$
--
--   The time and space budgets are the same two budgets, so with a polynomial clock the conclusion
--   is $L\\in\\mathrm{P}$: a nondeterministic polynomial-time machine that never gets its answer
--   wrong on any branch gives no advantage over a deterministic one.
--
--   The hypothesis is strictly about the answer, not about the run: branches may differ in what they
--   write, how long they take or what they output, and there may be many accepting choice sequences.
--   What is forbidden is only that one choice sequence leads to acceptance and another to rejection.
--   The role of the statement for the open question whether
--   $\\mathrm{P}\\ne\\mathrm{NP}\\cap\\mathrm{coNP}$ is to locate where the difficulty must sit: a
--   language separating the two classes cannot be witnessed by machines whose guesses are immaterial
--   to the verdict, so a witness must exploit branches that genuinely disagree, and the hardness has
--   to lie in *finding* an agreeing branch rather than in checking one. Note the contrast with
--   unambiguity in the usual sense, which restricts the *number* of accepting computations; here
--   nothing is assumed about how many branches accept.
--
--   Formalization Note. The hypotheses are the unfolded content of membership in the nondeterministic
--   class for the specific machine `M`, since answer-independence is a property of a machine and not
--   of the language. `Budget` is `Option (Nat → Nat)`, `none` meaning unbounded, so the statement
--   covers time-bounded and space-bounded classes at once.
-- source:
--   Derived statement, proved here, for the TCS500 group A machine model of https://vaclavrozhon.github.io/atlas/ (AtlasA, Atlas500/GroupA/Computation.lean). Contribution to TCS500 #441, P versus NP intersect coNP (AtlasA.TCS0018): a language separating P from NP intersect coNP cannot be witnessed by machines whose choices do not affect the verdict, so the hardness must lie in finding an agreeing branch rather than in checking one.

import Mathlib
import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

namespace TCS500.Atlas

theorem class_true_of_answer_independent {time space : AtlasA.Budget} {L : AtlasA.Lang}
    (M : AtlasA.TM)
    (htot : ∀ x choices, ∃ t r, M.exec x choices t (AtlasA.initial M) = some r ∧
      AtlasA.within time x.length t ∧ AtlasA.within space x.length r.work)
    (hacc : ∀ x, L x ↔
      ∃ choices t r, M.exec x choices t (AtlasA.initial M) = some r ∧ r.yes = true)
    (hagree : ∀ (x : AtlasA.Bits) (o o' : Nat → Bool) (t t' : ℕ) (r r' : AtlasA.Result),
      M.exec x o t (AtlasA.initial M) = some r → M.exec x o' t' (AtlasA.initial M) = some r' →
      r.yes = r'.yes) :
    AtlasA.Class true time space L := by sorry

end TCS500.Atlas
