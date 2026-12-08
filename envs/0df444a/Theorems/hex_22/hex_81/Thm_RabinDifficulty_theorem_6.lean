-- Prove2me | Theorems.hex_22.hex_81.Thm_RabinDifficulty_theorem_6
-- name    : RabinDifficulty.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:17.242596+00:00
-- url     : https://prove2.me/theorems/2281ccd8-916a-5c46-88a4-c3aaf8f0ff5c
-- title:
--   Theorem 6 — every primitive recursive set has a primitive recursive set with a harder decision problem
-- statement:
--   **Theorem 6.** For every measure on proofs and every primitive recursive set $S$ (its characteristic function is primitive recursive) there exists a primitive recursive set $R$ with $S\prec R$.
--
--   Differences from the source:
--   - encoding: a Post system has an arbitrary finite alphabet a_1,…,a_n containing | and =, finitely many axioms on it and finitely many production rules (p. 3; pp. 6-7) → symbols are natural numbers, | = 0 and = = 1; a system is a presentation (list of extra symbols, list of axioms, list of rules; alphabet = |, = and the listed symbols); an off-alphabet axiom or a rule with an off-alphabet fixed word or a conclusion variable occurring in no premise is never used; reason: every Post system of p. 3 has a presentation and every presentation denotes the Post system obtained by deleting its unusable axioms and rules, so the quantifiers range over the same systems; the lists give the Primcodable encoding needed for 'primitive recursive' in Definition 1
--   - encoding: a measure on proofs m(L,P) defined for pairs with P a proof of L, fixed in any given discussion; 'm is primitive recursive', 'ν is primitive recursive' (Definition 1) → an explicit, universally quantified m : ProofMeasure, a total function PostSystem → List Word → ℕ with Primrec₂ m, finiteness, and Primrec₂ ν for the Primcodable encoding; reason: being a proof is primitive recursive, so measures on proofs and their total primitive recursive extensions correspond; values off proofs are never used; the report's results 'apply to any measure on proofs satisfying the axioms' (p. 2)
--   - reading: 'integer' (values of m, arguments and values of functions, members of sets) → natural numbers ℕ; reason: the report codes integers by numerals n̄ = n+1 strokes, which exist for n ≥ 0 only
--   - encoding: 'primitive recursive' function or set → Mathlib's Nat.Primrec (of the characteristic function, for a set); reason: standard primitive recursion on ℕ; same functions
--   - encoding: g ≺ f for computable f, g: a system M computing g with, for every L computing f, an n₀ such that n₀ < n → F_M(n) < F_L(n) (Definition 4) → Harder m g f := PostComputable f ∧ ∃ M ω', Computes M ω' g ∧ ∀ L ω, Computes L ω f → ∃ n₀, ∀ n, n₀ < n → lengthFn m M ω' g n < lengthFn m L ω f n; reason: the definition is made for computable f; g is computable because M computes it; the measure is the fixed m of the discussion
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Theorem 6, p. 15

import Mathlib
import Definitions.hex_67.hex_b1.Def_RabinDifficulty_Harder

namespace RabinDifficulty

open PostSystem

/-- Theorem 6 (p. 15, PDF 18): for every measure on proofs and every primitive recursive set `S`
there is a primitive recursive set `R` with `S ≺ R`. -/
theorem theorem_6 (m : ProofMeasure) (S : Set ℕ) (hS : Nat.Primrec (charFn S)) :
    ∃ R : Set ℕ, Nat.Primrec (charFn R) ∧ HarderSet m S R := by sorry

end RabinDifficulty
