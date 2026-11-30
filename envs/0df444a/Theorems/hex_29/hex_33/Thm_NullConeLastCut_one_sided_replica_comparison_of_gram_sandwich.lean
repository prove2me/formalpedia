-- Prove2me | Theorems.hex_29.hex_33.Thm_NullConeLastCut_one_sided_replica_comparison_of_gram_sandwich
-- name    : NullConeLastCut.one_sided_replica_comparison_of_gram_sandwich
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T21:09:18.178828+00:00
-- url     : https://prove2.me/theorems/2933ecea-7fda-5ce4-8cd9-6794042c5eb2
-- title:
--   Eq. (5.38) — Uniform one-sided replica comparison from Gram bounds
-- statement:
--   At each stage let $A_n$ be the exact cutoff replica Gram matrix, assumed to be a positive contraction of positive trace, and let $S_n$ be a positive regular comparison Gram matrix in the same finite coordinates. Assume the order bounds $\alpha S_n\preceq A_n\preceq\beta S_n$ for positive constants $\alpha,\beta$ independent of the cutoff. Assume the regular ratio inequality $\rho(\operatorname{tr} S_n)^2\le\operatorname{tr}(S_n^2)$ at every stage.
--
--   Write $Z_{1,n},Z_{2,n}$ for the real traces of $A_n,A_n^2$ and $U_n,V_n$ for the real traces of $S_n,S_n^2$. Establish the joint estimate
--   $$
--   0<Z_{1,n},\qquad Z_{2,n}\le Z_{1,n}\le\beta U_n,\qquad
--   \alpha^2 V_n\le Z_{2,n},\qquad \rho U_n^2\le V_n.
--   $$
--
--   These uniform one-sided inequalities are the replica comparison needed for an absolute reflected mass bound. The Gram order bounds are a sufficient form of physical comparison data. The physical application requires the exact clock and the regular comparator to supply this data under a common normalization.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §5.2 and Appendix D.2. This is a sufficient-condition reduction for the physical lower-bound question after Eq. (5.38), with explicit interface assumptions. Exact and regular replica ratios, Eqs. (D.47)–(D.49). https://arxiv.org/html/2611.34924v1#A4.E47

import Mathlib.Analysis.Matrix.Order
open scoped Matrix MatrixOrder ComplexOrder

theorem NullConeLastCut.one_sided_replica_comparison_of_gram_sandwich
    (size : ℕ → ℕ) (A S : (n : ℕ) → Matrix (Fin (size n)) (Fin (size n)) ℂ)
    (α β ρ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (positiveA : ∀ n, 0 ≤ A n) (contractionA : ∀ n, A n ≤ 1)
    (nonzeroA : ∀ n, 0 < (A n).trace.re) (positiveS : ∀ n, 0 ≤ S n)
    (lower : ∀ n, α • S n ≤ A n) (upper : ∀ n, A n ≤ β • S n)
    (regular : ∀ n, ρ * (S n).trace.re ^ 2 ≤ ((S n) ^ 2).trace.re) :
    ∀ n, 0 < (A n).trace.re ∧
      ((A n) ^ 2).trace.re ≤ (A n).trace.re ∧
      (A n).trace.re ≤ β * (S n).trace.re ∧
      α ^ 2 * ((S n) ^ 2).trace.re ≤ ((A n) ^ 2).trace.re ∧
      ρ * (S n).trace.re ^ 2 ≤ ((S n) ^ 2).trace.re := by sorry
