-- Prove2me | Theorems.hex_34.hex_b2.Thm_UniformKIV_finite_rank_tail
-- name    : UniformKIV.finite_rank_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:06:18.454329+00:00
-- url     : https://prove2.me/theorems/34b2c556-f545-55f2-8a69-451b50409b66
-- title:
--   Projection tail $E\|(I-\Pi_m)U\|^2\le\sigma^2(\Sigma,m)+\varepsilon$
-- statement:
--   Let $H$ be a separable real Hilbert space, let $\rho$ be a probability law on $H$ with $\|x\|\le a$ for $\rho$-almost every $x$, and let $\Sigma=\int x\otimes x^*\,d\rho(x)$ be its second-moment operator, with Courant–Fischer eigenvalues $\nu_1(\Sigma)\ge\nu_2(\Sigma)\ge\dots$ and local width $\sigma^2(\Sigma,m)=\sum_{s>m}\nu_s(\Sigma)$. Then for every $m\ge0$ and every $\varepsilon>0$ there are $k\le m$ orthonormal vectors $v_1,\dots,v_k\in H$ such that, writing $\Pi x=\sum_{j\le k}\langle v_j,x\rangle v_j$ for the orthogonal projection onto their span,
--
--   $$\int_H\|x-\Pi x\|^2\,d\rho(x)\ \le\ \sigma^2(\Sigma,m)+\varepsilon .$$
--
--   In the source, $\Pi_m$ is the projection onto the top $m$ eigenvectors of $\Sigma$ and the computation $E\|(I-\Pi_m)U_i\|^2=\operatorname{tr}\{(I-\Pi_m)\Sigma\}=\sigma^2(m)$ feeds both tail bounds of the bounded coupling (Lemmas B.4 and B.6). The statement here only asks for an approximate minimiser, which is all those tail bounds need.
--
--   **Formalization Note.** `localWidth` is $\sigma(\Sigma,m)$, the square root of the tail sum of the Courant–Fischer eigenvalues.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v1, https://arxiv.org/abs/2302.06578v1, proof of Lemma B.4 (p. 27): E||(I-Pi_m)U_i||^2 = tr{(I-Pi_m)Sigma} = sigma^2(m); Lob, Singh and Vijaykumar, arXiv:2511.21603v3, Definition 3 (p. 10).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.finite_rank_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, k ≤ m ∧ ∃ v : Fin k → H, Orthonormal ℝ v ∧
      ∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ ≤ localWidth (∫ x, outer x x ∂ρ) m ^ 2 + ε := by sorry
