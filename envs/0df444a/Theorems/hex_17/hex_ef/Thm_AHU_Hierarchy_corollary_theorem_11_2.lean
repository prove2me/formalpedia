-- Prove2me | Theorems.hex_17.hex_ef.Thm_AHU_Hierarchy_corollary_theorem_11_2
-- name    : AHU.Hierarchy.corollary_theorem_11_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:08.87382+00:00
-- url     : https://prove2.me/theorems/17ef68db-625a-5878-a8cb-d2e728755721
-- title:
--   Corollary to Theorem 11.2: equivalence of semiextended regular expressions needs space and time c′c^√(n/log n) infinitely often
-- statement:
--   The equivalence problem for semiextended regular expressions requires $c'c^{\sqrt{n/\log n}}$ space and time for some constants $c'>0$ and $c>1$, and an infinity of $n$'s.
--
--   Differences from the source:
--   - reading: 'an encoding similar to that in Lemma 10.3' (footnote, p. 417): +, *, ∅, ε and parentheses denote themselves, the ith alphabet symbol is #w# with w decimal (p. 398) → AHU.Hierarchy.ERegex.encode: symbols are natural numbers written #decimal#, every composite expression fully parenthesized ((R+S), (RS), (R*), (R∩S), (¬R)), the alphabet of an expression is the set of symbols occurring in it; reason: the book leaves parenthesization and the alphabet of an encoded expression implicit; full parenthesization makes the code injective, and the expressions built in the proofs mention every symbol of their alphabet
--   - reading: an instance of the equivalence problem, a pair of expressions (encoding not specified) → the string encode R₁ ++ encode R₂; reason: the code is prefix-free, so the pair is recovered uniquely; the book's polynomial reduction from Theorem 11.2 applies to any such pairing
--   - generalization: an algorithm for the equivalence problem → any multitape DTM over Γ that, on the code of every pair of semiextended expressions, accepts iff they denote the same set (sets taken with Set.univ as alphabet, which does not matter without complement); nothing required on other inputs, no halting required; reason: every DTM deciding the problem satisfies the hypothesis
--   - encoding: space (time) complexity: the maximum over inputs of length n of the cells scanned (moves made), undefined if a head moves indefinitely right (does not halt) (pp. 30–31); log is base 2 (p. 3) → NDTM.spaceComplexity / NDTM.timeComplexity in ℕ∞ (⊤ where undefined), compared with ENNReal.ofReal (c′ * c ^ √(n / logb 2 n)); reason: Lean convention; same instances (an undefined complexity is at least every bound)
--   - reading: 'requires c′c^{√(n/log n)} space and time' → two conclusions, space and time, each with its own constants c′ > 0, c > 1 and infinitely many n; reason: both resources are claimed; separate constants as in Theorem 11.2
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Corollary to Theorem 11.2, p. 419

import Mathlib
import Definitions.hex_ac.hex_7e.Def_AHU_Hierarchy_NDTM
import Definitions.hex_fd.hex_33.Def_AHU_Hierarchy_ERegex_encode

/-!
Corollary to Theorem 11.2 — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer
Algorithms* (1974), p. 419.

"The equivalence problem for semiextended regular expressions requires `c′c^{√(n/log n)}` space
and time for some constants `c′ > 0` and `c > 1`, and an infinity of `n`'s."

An algorithm for the equivalence problem is a multitape DTM over `Γ` (`Sym`) which, on the
encoding `encode R₁ ++ encode R₂` of every pair of semiextended expressions, accepts exactly when
`R₁` and `R₂` denote the same set (a semiextended expression has no complement, so its set does
not depend on the alphabet; `Set.univ` is used).  Space and time are worst case over inputs of
length `n`; `log` is base 2.
-/

namespace AHU.Hierarchy

open scoped ENNReal

/-- **Corollary to Theorem 11.2** (p. 419). -/
theorem corollary_theorem_11_2 (M : NDTM Sym) (hdet : M.IsDeterministic)
    (hdec : ∀ R₁ R₂ : ERegex ℕ, R₁.IsSemiextended → R₂.IsSemiextended →
      (M.Accepts (R₁.encode ++ R₂.encode) ↔ R₁.denote Set.univ = R₂.denote Set.univ)) :
    (∃ c' c : ℝ, 0 < c' ∧ 1 < c ∧ ∀ N : ℕ, ∃ n ≥ N,
      ENNReal.ofReal (c' * c ^ Real.sqrt ((n : ℝ) / Real.logb 2 n)) ≤
        ((M.spaceComplexity n : ℕ∞) : ℝ≥0∞)) ∧
    (∃ c' c : ℝ, 0 < c' ∧ 1 < c ∧ ∀ N : ℕ, ∃ n ≥ N,
      ENNReal.ofReal (c' * c ^ Real.sqrt ((n : ℝ) / Real.logb 2 n)) ≤
        ((M.timeComplexity n : ℕ∞) : ℝ≥0∞)) := by sorry

end AHU.Hierarchy
