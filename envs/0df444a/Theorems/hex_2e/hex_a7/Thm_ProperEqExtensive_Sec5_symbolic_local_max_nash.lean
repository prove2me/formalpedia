-- Prove2me | Theorems.hex_2e.hex_a7.Thm_ProperEqExtensive_Sec5_symbolic_local_max_nash
-- name    : ProperEqExtensive.Sec5.symbolic_local_max_nash
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:47:38.482191+00:00
-- url     : https://prove2.me/theorems/2ea71a95-7daa-5d63-9df3-fef15e6d52e6
-- title:
--   Symbolic local optima of a potential are $\epsilon$-equilibria
-- statement:
--   This is the correctness core of **symbolic local search** in potential games: a profile that is locally optimal for the potential, with $\epsilon$ treated as a formal variable, is a Nash equilibrium for every sufficiently small real $\epsilon>0$.
--
--   Let $\iota$ be a finite set of players. Player $i$ has a finite nonempty set $A_i$ of symbolic strategies. For each profile $a\in\prod_i A_i$, utilities $u_i(a)$ and potential $\Phi(a)$ are real polynomials in $\epsilon$. Assume the exact-potential identity
--
--   $$
--   u_i(b,a_{-i})-u_i(a)=\Phi(b,a_{-i})-\Phi(a)\qquad\text{for all } i,\ a,\ b\in A_i .
--   $$
--
--   Write $P\prec Q$ if $P(\epsilon)<Q(\epsilon)$ for all sufficiently small $\epsilon>0$.
--
--   1. **Local optima are equilibria.** Suppose no unilateral deviation strictly improves the potential, that is, $\Phi(a)\not\prec\Phi(b,a_{-i})$ for all $i$ and $b$. Then there is $\epsilon_0>0$ such that for every $\epsilon\in(0,\epsilon_0)$, every player $i$ and every $b\in A_i$,
--
--   $$
--   u_i(b,a_{-i})(\epsilon)\le u_i(a)(\epsilon).
--   $$
--
--   2. **Existence.** Such a locally optimal profile exists.
--
--   In the framework of Anagnostides et al. (2025), invoked for Theorem 5.7(3), the states of the local search are profiles of symbolic strategies, for example vertices of perturbed strategy polytopes. The neighbours are unilateral deviations, and the cost is the potential compared in the order $\prec$. Part 1 says that every local optimum found by the search is an exact equilibrium of the perturbed game for all small $\epsilon$. Part 2 says the search problem is total.
--
--   **Formalization Note** "For all sufficiently small $\epsilon>0$" is the filter `nhdsWithin 0 (Set.Ioi 0)`. Strategies are abstract finite types, so the result applies to any symbolic perturbation scheme.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7(3) (PDF p. 18), invoking Anagnostides et al., The complexity of equilibrium refinements in potential games, arXiv:2511.03968, Theorems B.2/B.6 (symbolic local search in potential games).

import Mathlib

namespace ProperEqExtensive.Sec5

open Classical

theorem symbolic_local_max_nash {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ i, A i) → Polynomial ℝ) (Φ : (∀ i, A i) → Polynomial ℝ)
    (hpot : ∀ i a b, u i (Function.update a i b) - u i a = Φ (Function.update a i b) - Φ a) :
    (∀ a : ∀ i, A i, (∀ i b, ¬ ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
        (Φ a).eval ε < (Φ (Function.update a i b)).eval ε) →
      ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ i b,
        (u i (Function.update a i b)).eval ε ≤ (u i a).eval ε) ∧
    ∃ a : ∀ i, A i, ∀ i b, ¬ ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
        (Φ a).eval ε < (Φ (Function.update a i b)).eval ε := by sorry

end ProperEqExtensive.Sec5
