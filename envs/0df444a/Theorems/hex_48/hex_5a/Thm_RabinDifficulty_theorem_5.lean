-- Prove2me | Theorems.hex_48.hex_5a.Thm_RabinDifficulty_theorem_5
-- name    : RabinDifficulty.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:36.107437+00:00
-- url     : https://prove2.me/theorems/485ada82-4247-5efb-8dae-99e5378f8895
-- title:
--   Theorem 5 — every recursive set has a recursive set with a harder decision problem
-- statement:
--   **Theorem 5.** For every measure on proofs and every recursive set $S$ there exists a recursive set $R$ with $S\prec R$.
--
--   Differences from the source:
--   - encoding: a Post system has an arbitrary finite alphabet a_1,…,a_n containing | and =, finitely many axioms on it and finitely many production rules (p. 3; pp. 6-7) → symbols are natural numbers, | = 0 and = = 1; a system is a presentation (list of extra symbols, list of axioms, list of rules; alphabet = |, = and the listed symbols); an off-alphabet axiom or a rule with an off-alphabet fixed word or a conclusion variable occurring in no premise is never used; reason: every Post system of p. 3 has a presentation and every presentation denotes the Post system obtained by deleting its unusable axioms and rules, so the quantifiers range over the same systems; the lists give the Primcodable encoding needed for 'primitive recursive' in Definition 1
--   - encoding: a measure on proofs m(L,P) defined for pairs with P a proof of L, fixed in any given discussion; 'm is primitive recursive', 'ν is primitive recursive' (Definition 1) → an explicit, universally quantified m : ProofMeasure, a total function PostSystem → List Word → ℕ with Primrec₂ m, finiteness, and Primrec₂ ν for the Primcodable encoding; reason: being a proof is primitive recursive, so measures on proofs and their total primitive recursive extensions correspond; values off proofs are never used; the report's results 'apply to any measure on proofs satisfying the axioms' (p. 2)
--   - reading: 'integer' (values of m, arguments and values of functions, members of sets) → natural numbers ℕ; reason: the report codes integers by numerals n̄ = n+1 strokes, which exist for n ≥ 0 only
--   - reading: 'recursive set' S → RecursiveSet S: the characteristic function (1 on S, 0 off S) is PostComputable; reason: the Introduction calls the decision problem of S solvable iff S is recursive; Definition 4 (sets) compares sets through their characteristic functions
--   - encoding: g ≺ f for computable f, g: a system M computing g with, for every L computing f, an n₀ such that n₀ < n → F_M(n) < F_L(n) (Definition 4) → Harder m g f := PostComputable f ∧ ∃ M ω', Computes M ω' g ∧ ∀ L ω, Computes L ω f → ∃ n₀, ∀ n, n₀ < n → lengthFn m M ω' g n < lengthFn m L ω f n; reason: the definition is made for computable f; g is computable because M computes it; the measure is the fixed m of the discussion
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Theorem 5, p. 14

import Mathlib
import Definitions.hex_67.hex_b1.Def_RabinDifficulty_Harder

namespace RabinDifficulty

open PostSystem

/-- Theorem 5 (p. 14, PDF 17): for every measure on proofs and every recursive set `S` there is a
recursive set `R` with `S ≺ R`. -/
theorem theorem_5 (m : ProofMeasure) (S : Set ℕ) (hS : RecursiveSet S) :
    ∃ R : Set ℕ, RecursiveSet R ∧ HarderSet m S R := by sorry

end RabinDifficulty
