-- Prove2me | Theorems.hex_3f.hex_df.Thm_EqualPay_theorem_4_2
-- name    : EqualPay.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:25.407671+00:00
-- url     : https://prove2.me/theorems/3fdfc774-b8c3-548f-9e5c-156d7b528544
-- title:
--   Theorem 4.2 — with XOS rewards, polynomially many demand queries cannot beat ratio ⌊n^{1/7}⌋/8, unconstrained or equal-pay
-- statement:
--   For every degree $d$ there is $n_0$ such that for every $n\ge n_0$ there is $m$ with: for every randomized adaptive demand-query algorithm and every valid demand-answer rule, if the algorithm asks at most $(n+m)^d$ demand queries on every run on every valid instance with $n$ agents and $m$ actions, then some such instance with XOS $f:2^T\to[0,1]$ satisfies $E[\text{value of the output}]\cdot\lfloor n^{1/7}\rfloor\le8\,OPT_{unc}$ and $\le8\,OPT_{eq}$, the output valued at its best equilibrium (a non-contract output counts 0). So the expected ratio to the unconstrained optimum, and to the equal-pay optimum, is at least $\lfloor n^{1/7}\rfloor/8=\Omega(n^{1/7})$.
--
--   Differences from the source:
--   - reading: an (expected) approximation ratio of at least Ω(n^{1/7}) → OPT / E[value] ≥ ⌊n^{1/7}⌋/8, i.e. E[value] · ⌊n^{1/7}⌋ ≤ 8 · OPT, for all n ≥ n₀(d); reason: the proof's explicit ℓ/8 with ℓ = n^{1/7} 'for sufficiently large n' (pp. 20–21); written without division
--   - reading: polynomially many demand queries → at most (n + m)^d queries on every run, for every d (n₀ depending on d); reason: polynomial in the instance size; the bound is quantified before the instance
--   - generalization: the family n = ℓ^7 of the proof → every n ≥ n₀; reason: a lower bound for every large n; it specializes to n = ℓ^7
--   - generalization: a query bound on every instance → the query bound only on valid instances with these n and m; reason: a weaker hypothesis on the algorithm
--   - generalization: algorithms returning contracts → any output; a non-contract output is worth 0; reason: contract-valued algorithms are a special case with the same values
--   - reading: the same lower bound applies to equal-pay contracts → E[value] · ⌊n^{1/7}⌋ ≤ 8 · OPT_eq as a second conjunct; reason: OPT_eq ≤ OPT_unc, and an equal-pay algorithm's ratio is measured against OPT_eq
--   - reading: demand queries with unspecified ties → answers chosen by a rule depending on the prices and the demand set (every such rule); reason: what the proof's transfer argument (Lemma 4.10) needs
--   - reading: value and demand queries (Main Theorem 3) → demand queries only; reason: Theorem 4.2's own statement; the proof simulates value queries by demand queries ([NRTV07, Lemma 11.22], p. 20)
--   - encoding: max over contracts and their equilibria (Definition 5.1) → real sSup of the set of values; reason: the set contains u_P(0, ∅) = 0 and is bounded above, so sSup is the maximum whenever it exists
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Theorem 4.2, p. 16 (proof pp. 20–21); Main Theorem 3, p. 5

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_fa.hex_b5.Def_EqualPay_QueryAlg

set_option autoImplicit false

namespace EqualPay

/-- **Theorem 4.2** (arXiv:2601.15478v2, p. 16; proof pp. 20–21; Main Theorem 3, p. 5). When `f` is XOS, any
(possibly randomized) algorithm that makes only polynomially many demand queries achieves an (expected)
approximation ratio of at least `Ω(n^{1/7})` to the optimal profit over unconstrained contracts under
combinatorial actions; the same lower bound applies to equal-pay contracts.

**Formalization Note** Information-theoretic. For every degree `d` there is `n₀` such that for every `n ≥ n₀` there
is a number of actions `m` with: for every randomized adaptive demand-query algorithm and every valid demand-answer
rule, if the algorithm asks at most `(n + m)^d` queries on every run on every valid instance with `n` agents and
`m` actions, then some such instance with XOS `f : 2^T → [0, 1]` has
`E[value of the output] · ⌊n^{1/7}⌋ ≤ 8 · OPT_unc` and `≤ 8 · OPT_eq` (the output is valued at its best equilibrium;
a non-contract output counts `0`). -/
theorem theorem_4_2 :
    ∀ d : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ m : ℕ,
      ∀ (A : QueryAlg n m) (σ : DemandRule m), σ.IsValid →
        (∀ I : Instance n m, I.IsValid → A.QueriesAtMost σ I ((n + m) ^ d)) →
        ∃ I : Instance n m, I.IsValid ∧ IsXOS I.f ∧
          expectedOut (queryRun A σ I ((n + m) ^ d + 1) []) I.outValue * ⌊(n : ℝ) ^ ((1 : ℝ) / 7)⌋₊ ≤
            8 * I.OPTunc ∧
          expectedOut (queryRun A σ I ((n + m) ^ d + 1) []) I.outValue * ⌊(n : ℝ) ^ ((1 : ℝ) / 7)⌋₊ ≤
            8 * I.OPTeq := by sorry

end EqualPay
