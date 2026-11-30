-- Prove2me | Theorems.hex_13.hex_f3.Thm_GaussianBCSecondOrder_info_density_moments
-- name    : GaussianBCSecondOrder.info_density_moments
-- status  : Proved
-- author  : @Glitzy
-- created : 2026-11-27T16:49:32.276804+00:00
-- url     : https://prove2.me/theorems/13f3eb6a-7529-49d3-bc68-84e84cdf2f88
-- title:
--   Lemma 4, eqs. (55)–(56): moments of the information densities
-- statement:
--   These are the moment identities (55)–(56) of Lemma 4: the means, the variances and the cross-covariance of the three information densities of the superposition code.
--
--   Let $S_1>S_2>0$ be the signal-to-noise ratios and $\rho\in[-1,1]$ the noise correlation coefficient. The noise pairs $(Z_{1,i},Z_{2,i})$, $i=1,\dots,n$, are i.i.d. centered Gaussian with variances $1/S_1$, $1/S_2$ and covariance $\rho/\sqrt{S_1S_2}$. Fix $\alpha\in(0,1)$ and deterministic vectors $u^n,v^n\in\mathbb R^n$ satisfying (48):
--
--   $$
--   \|u^n\|^2=n(1-\alpha),\qquad\|v^n\|^2=n\alpha,\qquad\langle u^n,v^n\rangle=0 .
--   $$
--
--   Put $x^n=u^n+v^n$, $Y_j^n=x^n+Z_j^n$, $s_j=\alpha+1/S_j$, and let $\varphi_n(y;t)$ be the density of $\mathcal N(0,tI_n)$ at $y\in\mathbb R^n$. The information densities (49) are
--
--   $$
--   \iota_0=\log\frac{\varphi_n(Y_1^n-u^n;s_1)}{\varphi_n(Y_1^n;1+1/S_1)},\qquad
--   \iota_1=\log\frac{\varphi_n(Y_1^n-x^n;1/S_1)}{\varphi_n(Y_1^n-u^n;s_1)},\qquad
--   \iota_2=\log\frac{\varphi_n(Y_2^n-u^n;s_2)}{\varphi_n(Y_2^n;1+1/S_2)} .
--   $$
--
--   Write $\mathsf C(x)=\tfrac12\log(1+x)$, $\mathsf V(x)=\frac{x(x+2)}{2(x+1)^2}$, $\mathsf V(x,y)=\frac{x(y+2)}{2(x+1)(y+1)}$, and
--
--   $$
--   C_0(\alpha)=\mathsf C(S_1)-\mathsf C(\alpha S_1),\quad C_1(\alpha)=\mathsf C(\alpha S_1),\quad C_2(\alpha)=\mathsf C\Big(\frac{(1-\alpha)S_2}{1+\alpha S_2}\Big),
--   $$
--
--   $$
--   V_0(\alpha)=\mathsf V(S_1)+\mathsf V(\alpha S_1)-2\mathsf V(\alpha S_1,S_1),\quad V_1(\alpha)=\mathsf V(\alpha S_1),\quad V_2(\alpha)=\mathsf V(S_2)+\mathsf V(\alpha S_2)-2\mathsf V(\alpha S_2,S_2).
--   $$
--
--   Let also $V_{12}(\alpha,\rho)=\rho\big(\rho-2\sqrt{S_2/S_1}\big)\big(\mathsf V(\alpha S_1,\alpha S_2)-\mathsf V(\alpha S_1,S_2)\big)$.
--
--   **Lemma.** For every $n\ge3$, $\alpha\in(0,1)$, $\rho\in[-1,1]$ and every pair $u^n,v^n$ satisfying (48), with expectations taken over the noise,
--
--   $$
--   \mathbb E[\iota_j]=nC_j(\alpha),\qquad\mathrm{Var}(\iota_j)=nV_j(\alpha),\qquad j=0,1,2,
--   $$
--
--   $$
--   \mathrm{Cov}(\iota_1,\iota_2)=nV_{12}(\alpha,\rho).
--   $$
--
--   These identities give the centering and the covariance matrix $n\Sigma_\alpha(\rho)$ used in the normal approximation of the information densities, and hence the dispersion terms of the second-order region.
--
--   **Formalization Note** The statement is the first conjunct of the formal statement of Lemma 4, with the same binders. The information densities are functions of the noise sample, and the integral, variance and covariance are taken with respect to the product noise law.
-- source:
--   Vincent Y. F. Tan, Second-Order Asymptotics for the Scalar Gaussian Broadcast Channel, arXiv:2611.01583v1 (3 Nov 2026), https://arxiv.org/abs/2611.01583, p. 11, Lemma 4, eqs. (55)-(56), with eqs. (48), (49), (54)

import Definitions.hex_d8.hex_2d.Def_GaussianBCSecondOrder_Superposition

open MeasureTheory ProbabilityTheory Filter Topology

namespace GaussianBCSecondOrder
theorem info_density_moments (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    (∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v →
        (∫ z, info₀ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₀ S₁ α ∧
          variance (info₀ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₀ S₁ α) ∧
        (∫ z, info₁ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₁ S₁ α ∧
          variance (info₁ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₁ S₁ α) ∧
        (∫ z, info₂ S₂ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₂ S₂ α ∧
          variance (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₂ S₂ α) ∧
        covariance (info₁ S₁ α u v) (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) =
          n * V₁₂ S₁ S₂ α ρ) := by sorry
end GaussianBCSecondOrder
