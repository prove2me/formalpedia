-- Prove2me | Theorems.hex_16.hex_09.Thm_CarbonPricingTraffic_lemma_3_2
-- name    : CarbonPricingTraffic.lemma_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:54:24.725481+00:00
-- url     : https://prove2.me/theorems/16097f34-fa32-56f0-a475-a5d1e48a8270
-- title:
--   Lemma 3.2: smoothness of nonlinear asymmetric cost functions (after Perakis)
-- statement:
--   Let $\mathcal P$ be the set of commodity–path pairs of an instance. Let $c:\mathbb R^{\mathcal P}_{\ge0}\to\mathbb R^{\mathcal P}_{\ge0}$ be continuously differentiable with Jacobian $\mathrm J c$, and suppose its symmetric part
--
--   $$S(x)=\tfrac12\big((\mathrm Jc)(x)+(\mathrm Jc)(x)^\top\big)$$
--
--   is positive definite for every $x\in\mathbb R^{\mathcal P}_{\ge0}$. Suppose further that there are constants $A\ge1$ (measuring nonlinearity) and $\gamma\ge1$ (measuring asymmetry) with
--
--   $$v^\top S(x)\,v\le A\cdot v^\top S(y)\,v\quad\text{and}\quad \big\|S(x)^{-1/2}(\mathrm Jc)(x)\,S(x)^{-1/2}\big\|_2\le\gamma$$
--
--   for all $x,y\in\mathbb R^{\mathcal P}_{\ge0}$ and $v\in\mathbb R^{\mathcal P}$. Then $c$ is $(\alpha,\beta)$-smooth, that is,
--
--   $$\langle c(x),y\rangle\le\alpha\,\langle c(y),y\rangle+\beta\,\langle c(x),x\rangle\qquad\text{for all feasible flows }x,y,$$
--
--   with
--
--   $$(\alpha,\beta)=\begin{cases}\big(1,\ \tfrac{\gamma^2A}{4}\big), & \gamma^2\le \tfrac2A,\\[2pt] \big(\tfrac{\gamma^2A^2}{2}-A+1,\ \tfrac12\big), & \text{otherwise,}\end{cases}\qquad \frac{\alpha}{1-\beta}=\begin{cases}\dfrac{4}{4-\gamma^2A}, & \gamma^2\le\tfrac2A,\\[2pt] \gamma^2A^2-2(A-1), & \text{otherwise.}\end{cases}$$
--
--   This is the smoothness bound for nonseparable, nonlinear and asymmetric cost functions that the paper extracts from Perakis' price-of-anarchy analysis. Through Corollary 3.2 it bounds the implementability factor $\sigma(\mathcal C)$ of such classes.
--
--   **Formalization Note.** `Jc x` is the derivative of `c` within the orthant at `x` (one-sided at boundary points), and `Jc` is continuous on the orthant. Since $v^\top S(x)v=v^\top(\mathrm Jc)(x)v$, positive definiteness and the nonlinearity bound are stated with `Jc`. Because $S(x)$ is positive definite, the operator-norm bound is equivalent to $(u^\top(\mathrm Jc)(x)v)^2\le\gamma^2\,(u^\top S(x)u)(v^\top S(x)v)$ for all $u,v$, which is the form used. Smoothness is `IsSmooth` (Definition 3.1) on the feasible flows of an arbitrary instance.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 3.2 and footnote 3 (p. 16); after Perakis, The price of anarchy under nonlinear and asymmetric costs, Math. Oper. Res. 32 (2007), Theorem 2.5

import Mathlib
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Lemma 3.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Lemma 3.2, p. 16; after Perakis, Theorem 2.5). Let `c : ℝ^P_{≥0} → ℝ^P_{≥0}`
be continuously differentiable with Jacobian `Jc` whose symmetric part `S(x)` is positive definite,
and suppose `vᵀS(x)v ≤ A·vᵀS(y)v` and `‖S(x)^{-1/2} Jc(x) S(x)^{-1/2}‖₂ ≤ γ` with `A, γ ≥ 1`. Then
`c` is `(α, β)`-smooth with `(α, β) = (1, γ²A/4)` if `γ² ≤ 2/A` and `(γ²A²/2 − A + 1, 1/2)`
otherwise, and `α/(1−β)` is `4/(4−γ²A)` resp. `γ²A² − 2(A−1)`.

Formalization: `Jc x` is the derivative of `c` within the orthant at `x` (one-sided at the
boundary) and `Jc` is continuous on the orthant. Since `vᵀS(x)v = vᵀJc(x)v`, positive
definiteness and the nonlinearity bound are stated with `Jc`; the asymmetry bound
`‖S^{-1/2} Jc S^{-1/2}‖₂ ≤ γ` is stated in its equivalent form
`(uᵀJc(x)v)² ≤ γ² (uᵀS(x)u)(vᵀS(x)v)` for all `u, v`. -/
theorem lemma_3_2 (N : Inst) (c : N.Flow → N.Flow) (Jc : N.Flow → N.Flow →L[ℝ] N.Flow)
    (hderiv : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) →
      HasFDerivWithinAt c (Jc x) {z : N.Flow | ∀ ip, 0 ≤ z ip} x)
    (hcont : ContinuousOn Jc {z : N.Flow | ∀ ip, 0 ≤ z ip})
    (hnonneg : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ ip, 0 ≤ c x ip)
    (hpd : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ v : N.Flow, v ≠ 0 →
      0 < ∑ ip, v ip * Jc x v ip)
    (A γ : ℝ) (hA : 1 ≤ A) (hγ : 1 ≤ γ)
    (hnonlin : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) → ∀ v : N.Flow,
      ∑ ip, v ip * Jc x v ip ≤ A * ∑ ip, v ip * Jc y v ip)
    (hasym : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ u v : N.Flow,
      (∑ ip, u ip * Jc x v ip) ^ 2 ≤
        γ ^ 2 * (∑ ip, u ip * Jc x u ip) * (∑ ip, v ip * Jc x v ip)) :
    IsSmooth N c (if γ ^ 2 ≤ 2 / A then 1 else γ ^ 2 * A ^ 2 / 2 - A + 1)
        (if γ ^ 2 ≤ 2 / A then γ ^ 2 * A / 4 else 1 / 2) ∧
      (if γ ^ 2 ≤ 2 / A then 1 else γ ^ 2 * A ^ 2 / 2 - A + 1) /
          (1 - if γ ^ 2 ≤ 2 / A then γ ^ 2 * A / 4 else 1 / 2) =
        if γ ^ 2 ≤ 2 / A then 4 / (4 - γ ^ 2 * A) else γ ^ 2 * A ^ 2 - 2 * (A - 1) := by sorry

end CarbonPricingTraffic
