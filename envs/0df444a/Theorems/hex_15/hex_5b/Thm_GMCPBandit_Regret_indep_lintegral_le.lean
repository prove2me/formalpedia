-- Prove2me | Theorems.hex_15.hex_5b.Thm_GMCPBandit_Regret_indep_lintegral_le
-- name    : GMCPBandit.Regret.indep_lintegral_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:31:32.935425+00:00
-- url     : https://prove2.me/theorems/155bf6d9-a108-5315-9004-81d783755fb5
-- title:
--   Integrating out an independent covariate: $\mathbb E[F(H,X)]\le\mathbb E[B(H)]$ when $\int F(h,x)\,dP_X\le B(h)$
-- statement:
--   Let $(\Omega,\mathbb P)$ be a probability space, and let $H:\Omega\to\mathsf A$ and $X:\Omega\to\mathsf B$ be independent measurable random elements, with $\mathbb P_X$ the law of $X$. Let $F:\mathsf A\times\mathsf B\to[0,\infty]$ be jointly measurable and $B:\mathsf A\to[0,\infty]$ measurable, with
--   $$
--   \int F(h,x)\,d\mathbb P_X(x)\le B(h)\qquad\text{for every }h\in\mathsf A.
--   $$
--   Then
--   $$
--   \mathbb E\big[F(H,X)\big]\le\mathbb E\big[B(H)\big].
--   $$
--
--   In the regret analysis of the G-MCP-Bandit, $H$ is the history before time $t$ (covariates, rewards and coins of rounds $1,\dots,t-1$, together with the current coins), and $X=x_t$ is the fresh covariate, which is independent of $H$. The estimates $\beta^{\rm random}_k(t-1)$ and $\beta^{\rm whole}_k(t-1)$ are functions of $H$. The lemma justifies bounding the expected regret at time $t$ by first integrating over $x_t$ with the estimates frozen and then averaging over the history. Two uses: the margin condition A.2 bounds $\int\Delta_{ij}(x)\mathbf 1\{0<\Delta_{ij}(x)\le\gamma(h)\}\,d\mathcal P_x$ by $CR_{\max}\gamma(h)^2$ (from (EC.43) to (EC.44)); and a $\mathcal P_x$-null set of covariates where the first-level predictions are inaccurate is hit with probability zero.
--
--   **Formalization Note** Independence gives $\mathbb P_{(H,X)}=\mathbb P_H\otimes\mathbb P_X$, and the claim follows from Tonelli's theorem.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec6–ec7, proof of Theorem 1, (EC.43)–(EC.44) (expectation over x_t with the estimates fixed, A.2); p. 7, i.i.d. covariates

import Mathlib

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Conditioning on the history and integrating over the fresh covariate** (the step from (EC.43) to
(EC.44) in the proof of Theorem 1). If `H` and `X` are independent and `∫ F(h, x) dℙ_X(x) ≤ B(h)` for every
`h`, then `𝔼[F(H, X)] ≤ 𝔼[B(H)]` (nonnegative, extended-real integrands). -/
theorem indep_lintegral_le {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → α) (Xv : Ω → β)
    (hH : Measurable H) (hX : Measurable Xv) (hind : IndepFun H Xv P)
    (F : α → β → ENNReal) (hF : Measurable (Function.uncurry F)) (B : α → ENNReal)
    (hBm : Measurable B) (hB : ∀ h, ∫⁻ x, F h x ∂(P.map Xv) ≤ B h) :
    ∫⁻ ω, F (H ω) (Xv ω) ∂P ≤ ∫⁻ ω, B (H ω) ∂P := by sorry

end GMCPBandit.Regret
