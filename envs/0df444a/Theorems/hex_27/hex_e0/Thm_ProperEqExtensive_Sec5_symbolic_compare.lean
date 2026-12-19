-- Prove2me | Theorems.hex_27.hex_e0.Thm_ProperEqExtensive_Sec5_symbolic_compare
-- name    : ProperEqExtensive.Sec5.symbolic_compare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:44:49.764518+00:00
-- url     : https://prove2.me/theorems/27e0e9d1-e26f-501a-956c-87a4e3fd5846
-- title:
--   Comparing polynomials in a symbolic $\epsilon \to 0^+$
-- statement:
--   This is the comparison rule for **symbolic** perturbations: real polynomials in $\epsilon$ are compared as $\epsilon\to0^+$ by comparing their coefficient sequences lexicographically, starting from the constant term.
--
--   Let $p,q\in\mathbb R[\epsilon]$ with coefficients $p_k,q_k$. Then
--
--   1. $p(\epsilon)<q(\epsilon)$ for all sufficiently small $\epsilon>0$ if and only if there is an index $k$ with
--
--   $$
--   p_j=q_j\ \ (j<k)\qquad\text{and}\qquad p_k<q_k;
--   $$
--
--   2. $p(\epsilon)=q(\epsilon)$ for all sufficiently small $\epsilon>0$ if and only if $p=q$.
--
--   In particular, "eventually smaller as $\epsilon\to0^+$" is a strict total order on $\mathbb R[\epsilon]$, decided exactly from finitely many coefficients.
--
--   Theorem 5.7(3) obtains PLS membership from Lemma 5.4 and the framework of Anagnostides et al. (2025). That framework runs local search with $\epsilon$ treated as a formal variable: expected potentials and utilities of symbolic strategies are polynomials in $\epsilon$, and every improvement test is a comparison of such polynomials as $\epsilon\to0^+$. This lemma makes that test exact. It reduces the test to finitely many rational coefficient comparisons, so the cost function of the local search can be computed in polynomial time.
--
--   **Formalization Note** "For all sufficiently small $\epsilon>0$" is the filter `nhdsWithin 0 (Set.Ioi 0)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7(3) (PDF p. 18), invoking the framework of Anagnostides et al., The complexity of equilibrium refinements in potential games, arXiv:2511.03968, Lemma 3.9 (comparison of polynomials as eps -> 0+).

import Mathlib

namespace ProperEqExtensive.Sec5

theorem symbolic_compare (p q : Polynomial ℝ) :
    ((∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), p.eval ε < q.eval ε) ↔
        ∃ k, (∀ j < k, p.coeff j = q.coeff j) ∧ p.coeff k < q.coeff k) ∧
    ((∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), p.eval ε = q.eval ε) ↔ p = q) := by sorry

end ProperEqExtensive.Sec5
