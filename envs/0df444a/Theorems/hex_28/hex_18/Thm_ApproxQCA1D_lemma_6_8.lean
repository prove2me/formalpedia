-- Prove2me | Theorems.hex_28.hex_18.Thm_ApproxQCA1D_lemma_6_8
-- name    : ApproxQCA1D.lemma_6_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:16.32013+00:00
-- url     : https://prove2.me/theorems/2818217a-8cbc-5dc4-9beb-c8a0f98d21e7
-- title:
--   Lemma 6.8 — rounding nearly idempotent maps
-- statement:
--   There is a universal constant $c$ such that the following holds. Let $H$ be a finite-dimensional Hilbert space and let $\|\cdot\|$ be any submultiplicative norm on the algebra of linear maps $L(H)\to L(H)$. If a linear map $F:L(H)\to L(H)$ satisfies
--   $$\|F-F^2\|\le\varepsilon\le\tfrac18,$$
--   then there is a linear map $Q=\mathrm{round}(F)$ with $Q^2=Q$ and
--   $$\|F-Q\|\le c\,\varepsilon\,(\|F\|+1).$$
--   Moreover, $Q$ can be chosen so that $Q(x^*)=Q(x)^*$ for all $x\in L(H)$ whenever $F(x^*)=F(x)^*$ for all $x$.
--
--   This produces the exact idempotent whose image is the approximate intersection in Theorem 6.9.
--
--   **Formalization Note** No normalisation $\|\mathrm{id}\|=1$ is assumed. A single $Q$ satisfies all three conclusions.
--
--   Differences from the source:
--   - reading: L(H) / B(H) for a Hilbert space H → Matrix ι ι ℂ = B(ℂ^ι), H finite-dimensional; reason: Section 4 (p. 6): 'all algebras are finite-dimensional'; every finite-dimensional Hilbert space is some ℂ^ι
-- source:
--   D. Ranard, M. Walter, F. Witteveen, Approximate QCAs in one dimension using approximate algebras, arXiv:2603.08702v1, p. 14, Lemma 6.8

import Mathlib
import Definitions.hex_fd.hex_4c.Def_ApproxQCA1D_ApproxAlg

open scoped Matrix.Norms.L2Operator

namespace ApproxQCA1D

/-- Lemma 6.8 (arXiv:2603.08702v1, p. 14). There is a universal constant `c` such that: if a
linear map `F : L(H) → L(H)` satisfies `‖F - F²‖ ≤ ε ≤ 1/8` in some submultiplicative norm `‖·‖`
on the linear maps, there is an idempotent `Q = round(F)` (`Q² = Q`) with
`‖F - Q‖ ≤ c ε (‖F‖ + 1)`, and `Q` preserves adjoints (`Q(x*) = Q(x)*`) whenever `F` does. -/
theorem lemma_6_8 : ∃ c : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : Module.End ℂ (Matrix ι ι ℂ) → ℝ), IsSubmultNorm N →
    ∀ (F : Module.End ℂ (Matrix ι ι ℂ)) (ε : ℝ), N (F - F * F) ≤ ε → ε ≤ 1 / 8 →
    ∃ Q : Module.End ℂ (Matrix ι ι ℂ), Q * Q = Q ∧ N (F - Q) ≤ c * ε * (N F + 1) ∧
      ((∀ x, F (star x) = star (F x)) → ∀ x, Q (star x) = star (Q x)) := by sorry

end ApproxQCA1D
