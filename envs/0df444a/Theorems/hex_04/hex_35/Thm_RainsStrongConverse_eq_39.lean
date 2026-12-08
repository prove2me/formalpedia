-- Prove2me | Theorems.hex_04.hex_35.Thm_RainsStrongConverse_eq_39
-- name    : RainsStrongConverse.eq_39
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:06.752168+00:00
-- url     : https://prove2.me/theorems/04353fe2-afb2-54b5-8c31-400cc2b77467
-- title:
--   Eq. (39) — quasi-convexity of the Rényi Rains relative entropy for $\alpha>1$
-- statement:
--   Let $\alpha>1$. If a bipartite state decomposes as $\rho_{AB}=\int d\mu(x)\,\rho^x_{AB}$, with $\mu$ a probability measure and $x\mapsto\rho^x_{AB}$ an integrable family of states, then
--   $$\widetilde R_\alpha(\rho_{AB})\ \le\ \sup_x\widetilde R_\alpha(\rho^x_{AB}).$$
--
--   Differences from the source:
--   - reading: ρ_AB = ∫ dμ(x) ρ^x_AB → μ a probability measure on a measurable space, each entry of x ↦ ρ^x_AB integrable, and ρ_AB the entrywise (equivalently Bochner) integral; reason: the paper does not specify μ or the integral; a decomposition of a state into states needs a probability measure, and finite convex combinations are the finitely supported case
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Eq. (39) (Section III-C, p. 6), p. 6

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Eq. (39) (Section III-C, p. 6): for `α > 1` the Rényi Rains relative
entropy is quasi-convex: if `ρ_AB = ∫ dμ(x) ρ^x_AB` for a probability measure `μ` and a family
of states `ρ^x_AB` (entrywise Bochner integral of an integrable family), then
`R̃_α(ρ_AB) ≤ sup_x R̃_α(ρ^x_AB)`. -/
theorem eq_39 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (α : ℝ) (hα : 1 < α)
    {X : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] (ρx : X → Matrix (a × b) (a × b) ℂ)
    (hρx : ∀ x, IsDensity (ρx x))
    (hint : ∀ i j, MeasureTheory.Integrable (fun x => ρx x i j) μ)
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ∀ i j, ρ i j = ∫ x, ρx x i j ∂μ) :
    renyiRains α ρ ≤ ⨆ x, renyiRains α (ρx x) := by sorry

end RainsStrongConverse
