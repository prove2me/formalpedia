-- Prove2me | Theorems.hex_36.hex_9b.Thm_CarbonPricingTraffic_section_7_affine_market_prices_breakpoint
-- name    : CarbonPricingTraffic.section_7_affine_market_prices_breakpoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:10:56.956866+00:00
-- url     : https://prove2.me/theorems/369b26f6-dcfc-54a7-a9f1-1228403547c7
-- title:
--   Non-separable affine travel times: market equilibrium prices of a credit scheme form $\{\lambda^*\}$, $[\lambda^*,\infty)$ or $[\lambda^*,t_k]$ with $t_k$ a breakpoint
-- statement:
--   For strictly monotone affine travel times, including non-symmetric ones for which no potential function exists, the market equilibrium prices of a tradable credit scheme have an exact combinatorial description in terms of the breakpoints of the equilibrium curve. This extends the structure behind Lemma 5.6 and Theorem 5.3 beyond travel times with a convex potential and beyond separable costs.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. Let $g$ be constant credit charges, write $G(x)=\sum_p g_p x_p$, and let $x(\lambda)$ be the unique Wardrop equilibrium at credit price $\lambda$. There are breakpoints $0=t_0<\dots<t_n$ with $n\le 2\cdot2^{|P|}$ such that $x$ is affine on each $[t_{k-1},t_k]$ and on $[t_n,\infty)$.
--
--   Let $B$ be a feasible number of credits, i.e. $G(x(\lambda))\le B$ for some $\lambda\ge0$. Since equilibria are unique, a price $\lambda\ge0$ is a market equilibrium price exactly when
--   $$G(x(\lambda))\le B\qquad\text{and}\qquad \lambda\,\bigl(G(x(\lambda))-B\bigr)=0 .$$
--   Let $M$ be the set of these prices. Then:
--
--   1. $M$ has a least element $\lambda^*$;
--   2. every market equilibrium price $\lambda\in M$ has the same equilibrium flow, $x(\lambda)=x(\lambda^*)$;
--   3. $M$ is one of
--   $$\{\lambda^*\},\qquad [\lambda^*,\infty),\qquad [\lambda^*,t_k]\ \text{ for a breakpoint } t_k>\lambda^* .$$
--
--   So the whole interval of market equilibrium prices is determined by $\lambda^*$ and a single breakpoint of the equilibrium curve. The credit price is indeterminate only on a stretch where the equilibrium flow does not move at all.
--
--   **Formalization Note.** The breakpoints and pieces use the platform predicate `AffineOnSet` from `Def_CarbonPricingTraffic_PiecewiseAffine`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Section 5.3 (pp. 33-35), market equilibria of tradable credit schemes, Lemma 5.6 (p. 34) and Theorem 5.3 (p. 35); Theorem 5.1 (p. 27); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: the market equilibrium prices of a
tradable credit scheme form a closed interval whose upper end is a breakpoint of the equilibrium
curve or `∞`, with one common flow** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–35: market equilibria `x ∈ WE(λ)`,
`G(x) ≤ B`, `λ (G(x) − B) = 0`, Lemma 5.6 and Theorem 5.3, there for travel times with a convex
potential and separable piecewise-affine travel times; Section 7, p. 40). Let
`τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every
nonzero `z`; `A` need not be symmetric, so no potential need exist), constant credit charges `g`, and
`G(x) = ∑_p g_p x_p`. Then the unique-equilibrium curve `x(λ)` has breakpoints
`0 = t_0 < … < t_n`, `n ≤ 2 · 2^|P|`, with `x` affine on each `[t_{k-1}, t_k]` and on `[t_n, ∞)`,
and for every feasible number of credits `B` (met at some price `λ ≥ 0`) the set `M` of market
equilibrium prices `λ ≥ 0` (`G(x(λ)) ≤ B`, `λ (G(x(λ)) − B) = 0`) has a least element `λ*`, all
market equilibria share the flow `x(λ*)`, and `M` is `{λ*}`, `[λ*, ∞)`, or `[λ*, t_k]` for some
breakpoint `t_k > λ*`. -/
theorem section_7_affine_market_prices_breakpoint (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 * 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        AffineOnSet xf (Set.Ici (t (Fin.last n))) ∧
        ∀ B : ℝ, (∃ l, 0 ≤ l ∧ N.G1 g0 (xf l) ≤ B) →
          let M : Set ℝ := {l | 0 ≤ l ∧ N.G1 g0 (xf l) ≤ B ∧ l * (N.G1 g0 (xf l) - B) = 0}
          ∃ ls ∈ M, (∀ l ∈ M, ls ≤ l ∧ xf l = xf ls) ∧
            (M = {ls} ∨ M = Set.Ici ls ∨ ∃ k : Fin (n + 1), ls < t k ∧ M = Set.Icc ls (t k)) := by sorry

end CarbonPricingTraffic
