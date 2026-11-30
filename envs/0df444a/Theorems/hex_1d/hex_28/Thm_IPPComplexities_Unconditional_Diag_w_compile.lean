-- Prove2me | Theorems.hex_1d.hex_28.Thm_IPPComplexities_Unconditional_Diag_w_compile
-- name    : IPPComplexities.Unconditional.Diag.w_compile
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:47:04.829883+00:00
-- url     : https://prove2.me/theorems/1d28760b-7281-53d1-86c4-f82392971223
-- title:
--   Counter programs run on a single-tape Turing machine with quadratic overhead
-- statement:
--   Let $p$ be a *counter program* (definition `IPPComplexities_Unconditional_DiagLang`): a structured program over finitely many natural-number registers $c_0,c_1,\dots$ with instructions *increment*, *decrement* (truncated at $0$), *pop* (remove the first bit of the remaining input and add it to a register), *while $c_k\neq 0$ do* and sequencing, executed with a step-count semantics $\mathrm{WEval}$.
--
--   Then there are a finite deterministic single-tape Turing machine $M$ over the tape alphabet $\{\text{blank},0,1\}$ and a constant $C>0$ such that, whenever $p$ started from all-zero registers on input $w\in\{0,1\}^*$ terminates after $t$ counted steps with final registers $c$, the machine $M$ started on $w$ halts within
--
--   $$
--   s\le C\,(t+|w|+1)^2
--   $$
--
--   steps, with verdict $1$ if and only if $c_0\neq 0$.
--
--   This is the standard simulation of a register machine by a one-tape Turing machine, where registers are kept in unary on the tape; it turns the cost bound of the decision procedure of Theorem 1.1 into a Turing-machine time bound.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9), decidability of $\Pi$ in double-exponential time

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode

namespace IPPComplexities.Unconditional.Diag

/-- Counter programs compile to finite deciders with quadratic overhead; the verdict is
"counter 0 is nonzero" at the end of the run. -/
theorem w_compile (p : WProg) : ∃ (M : Decider) (C : ℕ), 0 < C ∧
    ∀ (w : List Bool) (c : ℕ → ℕ) (i : List Bool) (t : ℕ), WEval p (fun _ => 0) w c i t →
      ∃ s, s ≤ C * (t + w.length + 1) ^ 2 ∧ StopsWith M w s (decide (c 0 ≠ 0)) := by sorry

end IPPComplexities.Unconditional.Diag
