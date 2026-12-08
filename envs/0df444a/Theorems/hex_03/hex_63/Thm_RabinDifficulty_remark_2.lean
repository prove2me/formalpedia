-- Prove2me | Theorems.hex_03.hex_63.Thm_RabinDifficulty_remark_2
-- name    : RabinDifficulty.remark_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:46:37.446921+00:00
-- url     : https://prove2.me/theorems/0363cd56-432d-597d-ac6f-4be31fcbe350
-- title:
--   Remark 2 — $F_L$ is computable; for primitive recursive $f$ some system has primitive recursive $F_L$
-- statement:
--   **Remark 2.** Fix a measure on proofs $m$. (i) For every pair $(L,\omega)$ computing $f$, the length of computation function $F_L$ is computable. (ii) If $f$ is primitive recursive, there is a pair $(L,\omega)$ computing $f$ such that $F_L$ is primitive recursive. Both clauses are stated for every measure on proofs; the report's argument for (ii) (Kleene's equation calculus translated into a Post system) is not part of the statement.
--
--   Differences from the source:
--   - encoding: a Post system has an arbitrary finite alphabet a_1,…,a_n containing | and =, finitely many axioms on it and finitely many production rules (p. 3; pp. 6-7) → symbols are natural numbers, | = 0 and = = 1; a system is a presentation (list of extra symbols, list of axioms, list of rules; alphabet = |, = and the listed symbols); an off-alphabet axiom or a rule with an off-alphabet fixed word or a conclusion variable occurring in no premise is never used; reason: every Post system of p. 3 has a presentation and every presentation denotes the Post system obtained by deleting its unusable axioms and rules, so the quantifiers range over the same systems; the lists give the Primcodable encoding needed for 'primitive recursive' in Definition 1
--   - reading: rules 'produce' their conclusion from premises with 'variable words'; proofs and theorems 'defined in the usual way' (p. 3) → one assignment of words on the alphabet, the empty word included, to the variables (named by naturals, so a variable may recur), shared by all premises and the conclusion; each instantiated premise must occur earlier in the proof (a word may serve several premises); a proof is a nonempty word sequence, repetitions allowed, and proves its last word; reason: the report does not fix these conventions; these are Post's canonical-system conventions with the most permissive choices
--   - encoding: a measure on proofs m(L,P) defined for pairs with P a proof of L, fixed in any given discussion; 'm is primitive recursive', 'ν is primitive recursive' (Definition 1) → an explicit, universally quantified m : ProofMeasure, a total function PostSystem → List Word → ℕ with Primrec₂ m, finiteness, and Primrec₂ ν for the Primcodable encoding; reason: being a proof is primitive recursive, so measures on proofs and their total primitive recursive extensions correspond; values off proofs are never used; the report's results 'apply to any measure on proofs satisfying the axioms' (p. 2)
--   - reading: 'computable', 'recursive' function → PostComputable f: some pair (L, ω) computes f in the sense of Definition 2; reason: this is the report's own definition of computable (recursive), Definition 2, p. 7
--   - encoding: 'primitive recursive' function or set → Mathlib's Nat.Primrec (of the characteristic function, for a set); reason: standard primitive recursion on ℕ; same functions
--   - encoding: F_L(n) = min over proofs P of ω n̄ = (f(n))‾ in L of m(L,P) (Definition 3) → lengthFn m L ω f n := sInf of the set of these values in ℕ; reason: whenever (L, ω) computes f the set is nonempty and sInf is the attained minimum; F_L is only used for computing pairs
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Remark 2, p. 8

import Mathlib
import Definitions.hex_df.hex_35.Def_RabinDifficulty_lengthFn

namespace RabinDifficulty

open PostSystem

/-- Remark 2 (p. 8, PDF 11), both clauses, for every measure on proofs `m`:
(i) for every pair `(L, ω)` computing `f`, `F_L` is computable;
(ii) if `f` is primitive recursive, some pair `(L, ω)` computing `f` has `F_L` primitive
recursive. -/
theorem remark_2 (m : ProofMeasure) :
    (∀ (L : PostSystem) (ω : Word) (f : ℕ → ℕ), Computes L ω f →
        PostComputable (lengthFn m L ω f)) ∧
      (∀ f : ℕ → ℕ, Nat.Primrec f →
        ∃ (L : PostSystem) (ω : Word), Computes L ω f ∧ Nat.Primrec (lengthFn m L ω f)) := by sorry

end RabinDifficulty
