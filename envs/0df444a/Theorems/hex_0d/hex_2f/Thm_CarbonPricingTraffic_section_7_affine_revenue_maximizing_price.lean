-- Prove2me | Theorems.hex_0d.hex_2f.Thm_CarbonPricingTraffic_section_7_affine_revenue_maximizing_price
-- name    : CarbonPricingTraffic.section_7_affine_revenue_maximizing_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:53:29.562082+00:00
-- url     : https://prove2.me/theorems/0d2f2a85-d22a-55dc-9676-da0ded40ca90
-- title:
--   Non-separable affine travel times: the revenue-maximizing carbon price is a breakpoint or the vertex $-r_1/(2r_2)$ of the revenue parabola on its piece
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the carbon price that maximizes the regulator's revenue can be found exactly. It is either one of finitely many breakpoints of the equilibrium curve, or the vertex of the concave revenue parabola on one of its pieces.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. Let $g$ be constant externality factors, $G(x)=\sum_pg_px_p$, and suppose that the minimum feasible emission is zero: $G(y)\ge0$ for every feasible flow $y$, with equality for some feasible $y$. Let $x(\lambda)$ be the unique Wardrop equilibrium at price $\lambda$, and let
--   $$R(\lambda)=\lambda\,G\bigl(x(\lambda)\bigr)$$
--   be the carbon revenue.
--
--   There are breakpoints $0=t_0<\dots<t_n$ with $n\le2^{|P|}$ such that $x$ is affine on each $[t_{k-1},t_k]$ and constant on $[t_n,\infty)$. Moreover, there is a revenue-maximizing price $\lambda_R\in[0,t_n]$, i.e.
--   $$R(\lambda)\le R(\lambda_R)\qquad\text{for all }\lambda\ge0,$$
--   and one of the following holds.
--
--   1. $\lambda_R$ is one of the breakpoints $t_0,\dots,t_n$.
--   2. For some $k$, $t_{k-1}<\lambda_R<t_k$. On $[t_{k-1},t_k]$ the revenue is a quadratic $R(\lambda)=r_1\lambda+r_2\lambda^2$ with $r_2<0$, and
--   $$\lambda_R=-\frac{r_1}{2r_2}.$$
--
--   The revenue maximization problem therefore reduces to comparing $R$ at at most $2^{|P|}+1$ breakpoints and at the vertices of at most $2^{|P|}$ parabolas. When the minimum feasible emission is zero, revenue vanishes beyond $t_n$, so this is the Laffer-curve situation and the maximizer lies before the last breakpoint.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Section 1.2 (p. 8, toll revenue); Theorem 5.1 (p. 27); proof of Theorem 5.2 (pp. 32-33); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: a revenue-maximizing carbon price exists
and is a breakpoint of the equilibrium curve or the vertex of the revenue parabola on its piece**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2:
revenue `λ G(x)` as in the minimum-revenue toll literature of Section 1.2, p. 8; Theorem 5.1, p. 27,
and the explicit computations in the proof of Theorem 5.2, pp. 32–33; Section 7, p. 40, extending
the algorithms beyond separable piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p`
with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be
symmetric), constant externality factors `g`, `G(x) = ∑_p g_p x_p`, and suppose the minimum feasible
emission is `0` (`G ≥ 0` on feasible flows and `G(y) = 0` for some feasible `y`). Then the
unique-equilibrium curve `x(λ)` has breakpoints `0 = t_0 < … < t_n`, `n ≤ 2^|P|`, is affine on each
`[t_{k-1}, t_k]` and constant on `[t_n, ∞)`, and there is a price `λ_R ∈ [0, t_n]` maximizing the
carbon revenue `R(λ) = λ G(x(λ))` over all `λ ≥ 0` such that either `λ_R` is a breakpoint, or
`t_{k-1} < λ_R < t_k` for some `k`, `R(λ) = r₁ λ + r₂ λ²` on `[t_{k-1}, t_k]` with `r₂ < 0`, and
`λ_R = −r₁ / (2 r₂)`. -/
theorem section_7_affine_revenue_maximizing_price (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q)
    (hG0 : ∀ y ∈ N.feasible, 0 ≤ N.G1 g0 y) (hGz : ∃ y ∈ N.feasible, N.G1 g0 y = 0) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        (∀ l, t (Fin.last n) ≤ l → xf l = xf (t (Fin.last n))) ∧
        ∃ lR : ℝ, 0 ≤ lR ∧ lR ≤ t (Fin.last n) ∧
          (∀ l, 0 ≤ l → l * N.G1 g0 (xf l) ≤ lR * N.G1 g0 (xf lR)) ∧
          ((∃ k : Fin (n + 1), lR = t k) ∨
            ∃ k : Fin n, t k.castSucc < lR ∧ lR < t k.succ ∧ ∃ r₁ r₂ : ℝ, r₂ < 0 ∧
              (∀ s ∈ Set.Icc (t k.castSucc) (t k.succ), s * N.G1 g0 (xf s) = r₁ * s + r₂ * s ^ 2) ∧
              lR = -r₁ / (2 * r₂)) := by sorry

end CarbonPricingTraffic
