-- Prove2me | Theorems.hex_34.hex_08.Thm_CarbonPricingTraffic_section_3_1_wardrop_closed_graph
-- name    : CarbonPricingTraffic.section_3_1_wardrop_closed_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:32:32.30048+00:00
-- url     : https://prove2.me/theorems/3408509a-6785-558e-86f8-6d111a4b7ed3
-- title:
--   The equilibrium correspondence $\lambda\mapsto\mathrm{WE}(\lambda)$ has a closed graph
-- statement:
--   Let the travel times $\tau$ and the externality functions $g_j$ ($j\in J$) be continuous on the feasible set $F$. If price vectors $\lambda^{(n)}\to\lambda$ and flows $x^{(n)}\to x$ satisfy
--   $$
--   x^{(n)}\in\mathrm{WE}\big(\lambda^{(n)}\big)\qquad\text{for all } n,
--   $$
--   then $x\in\mathrm{WE}(\lambda)$. In other words, the equilibrium correspondence $\lambda\mapsto\mathrm{WE}(\lambda)$ has a closed graph.
--
--   This is the closed-graph property used for the Kakutani argument in the proof of Theorem 3.4. It also generalises the limit step in the proof of Claim 5.1, which there relies on convex potentials, to arbitrary continuous (possibly non-integrable) travel time and externality functions.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.4 (p. 15, closed graph of Gamma) and proof of Claim 5.1 (p. 34)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Closed graph of the equilibrium correspondence** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.4, p. 15: "`Γ` has a
closed graph, since the objective functions of the problems are continuous in the input", and the
proof of Claim 5.1, p. 34, where limits of equilibria are equilibria). Let `τ` and every `g_j` be
continuous on `F`. If prices `λ_n → λ` and flows `x_n → x` with `x_n ∈ WE(λ_n)` for all `n`, then
`x ∈ WE(λ)`. No potentials are needed. -/
theorem section_3_1_wardrop_closed_graph (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ContinuousOn (g j) N.feasible) (lam : ℕ → J → ℝ) (xs : ℕ → N.Flow)
    (lam₀ : J → ℝ) (x₀ : N.Flow) (hlam : Filter.Tendsto lam Filter.atTop (nhds lam₀))
    (hx : Filter.Tendsto xs Filter.atTop (nhds x₀)) (hW : ∀ n, xs n ∈ N.WE τ g (lam n)) :
    x₀ ∈ N.WE τ g lam₀ := by sorry

end CarbonPricingTraffic
