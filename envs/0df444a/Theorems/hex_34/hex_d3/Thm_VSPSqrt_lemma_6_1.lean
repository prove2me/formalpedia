-- Prove2me | Theorems.hex_34.hex_d3.Thm_VSPSqrt_lemma_6_1
-- name    : VSPSqrt.lemma_6_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:41:44.299635+00:00
-- url     : https://prove2.me/theorems/34d3e2b2-85a6-519f-bf37-ccbb7a8dcb3b
-- title:
--   Lemma 6.1 — moment growth of partial tensors
-- statement:
--   Let $A$ be a real tensor of order $r$ and $G_1,\dots,G_r$ independent standard Gaussian vectors. For $T\subseteq[r]$, let $\varphi_T=\sup\{|A(x_T,G_{T^c})|:|x_a|\le1,\ a\in T\}$ and $H_T(s)=\|\varphi_T\|_s^2$. Then
--   $$H_T(2)\le\|A\|_{\rm HS}^2,$$
--   and for every $s\ge2$, $H_T$ is differentiable at $s$ with
--   $$H_T'(s)\le\sum_{b\notin T}H_{T\cup\{b\}}(s).$$
--
--   This is the log-Sobolev moment-growth step for Theorem 6.4.
--
--   **Formalization Note.** Differentiability at each $s\ge2$ is part of the conclusion.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 6, Lemma 6.1, eq. (6.1), p. 18

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_6_1 {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r)) :
    momentGrowth A T 2 ≤ hsNorm A ^ 2 ∧
      ∀ s : ℝ, 2 ≤ s → ∃ D : ℝ, HasDerivAt (momentGrowth A T) D s ∧
        D ≤ ∑ b ∈ Finset.univ \ T, momentGrowth A (insert b T) s := by sorry
end VSPSqrt
