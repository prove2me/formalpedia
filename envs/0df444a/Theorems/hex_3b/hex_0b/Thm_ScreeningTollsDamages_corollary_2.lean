-- Prove2me | Theorems.hex_3b.hex_0b.Thm_ScreeningTollsDamages_corollary_2
-- name    : ScreeningTollsDamages.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:00.651268+00:00
-- url     : https://prove2.me/theorems/3b0bd475-1b71-520f-bcfe-38cc5af46145
-- title:
--   Corollary 2 — with heterogeneous toll costs, increasing weighted inverse anti-hazard ratios make the market-clearing toll mechanism optimal
-- statement:
--   In the heterogeneous toll-cost model of Section 7 ($r \in [\underline r, \bar r]$, $\underline r > 0$, $\tilde F$ with full support, $\gamma = 0$, transformed distribution $G$ with density $g$ on $[0, 1/\underline r]^2$, $\lambda = E[r \mid a/r, b/r]$), suppose the designer is restricted to quality rules on $[0, 1/\underline r]^2$ that are piecewise continuously differentiable in each dimension, $s_A, s_B > 0$, $s_A + s_B \le 1$, $g$ is strictly positive on the interior of the type space, $g$ and $\lambda g$ are Lipschitz continuous, and the weighted inverse anti-hazard ratios $\int_0^{\hat a} \lambda g(\hat v, \hat b)\,d\hat v / g(\hat a, \hat b)$ and $\int_0^{\hat b} \lambda g(\hat a, \hat v)\,d\hat v / g(\hat a, \hat b)$ are increasing in both arguments, at least one monotonicity strict for each ratio. Then market-clearing tolls (under $G$) exist and the market-clearing toll mechanism is optimal for the transformed objective (19) $\int \lambda u\,dG$.
--
--   Differences from the source:
--   - reading: the market-clearing toll mechanism is optimal → market-clearing tolls under G exist and the toll mechanism with them is optimal for (19) among feasible Assumption-2 mechanisms on [0, 1/r̲]²; reason: the corollary presupposes the market-clearing tolls; with s_A + s_B ≤ 1 and g > 0 they exist
--   - reading: the weighted ratios are increasing in both arguments → monotonicity (and strictness) on the interior (0, 1/r̲) of the value range; reason: g is assumed positive only on the interior; on the edges the ratios may be undefined (division by g = 0)
--   - encoding: the transformed model: G the distribution of (a/r, b/r), density g, λ(â, b̂) = E[r | a/r = â, b/r = b̂] → G = image of F̃ under (a,b,r) ↦ (a/r, b/r) equals the density-g measure on [0, 1/r̲]²; λ any version of the conditional expectation (∫_{(a/r,b/r)∈S} r dF̃ = ∫_S λ dG); mechanisms on [0, 1/r̲]² with supply measured under G; reason: the reformulation of pp. 27-28; the Lipschitz hypothesis on λg fixes the continuous version on the interior
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Corollary 2, p. 28

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech
import Definitions.hex_10.hex_2a.Def_ScreeningTollsDamages_TollCostModel

namespace ScreeningTollsDamages

open Mechanism

/-- **Corollary 2** (arXiv:2508.04456v6, Corollary 2, p. 28). Suppose the designer is restricted to
quality rules `x : [0, 1/r̲]² → [0, 1]` that are piecewise continuously differentiable in each
dimension, and suppose that total supply does not exceed the mass of agents: `s_A + s_B ≤ 1`.
Let `g` denote the density of `G`, suppose that `g` is strictly positive on the interior of the
type space, and that `g` and `λg` are Lipschitz continuous. Moreover, assume that the weighted
inverse anti-hazard ratios `∫_0^â λ(v̂, b̂) g(v̂, b̂) dv̂ / g(â, b̂)` and
`∫_0^b̂ λ(â, v̂) g(â, v̂) dv̂ / g(â, b̂)` are increasing in both arguments, and that for each ratio
at least one of the two monotonicities is strict. Then the market-clearing toll mechanism is
optimal.

**Formalization Note** Section 7 model (pp. 27-28, `TollCostModel`): types `(a, b, r)` with
`r ∈ [r̲, r̄]`, `r̲ > 0`, full support on `[0, 1]² × [r̲, r̄]`, `γ = 0`; `G` is the law of
`(a/r, b/r)` with density `g` on `[0, 1/r̲]²` and `λ(â, b̂) = E[r | a/r = â, b/r = b̂]`. The
designer maximizes the transformed objective (19) `∫ λ u dG` over feasible mechanisms on
`[0, 1/r̲]²` (supply measured under `G`) satisfying Assumption 2 there; `s_A, s_B > 0`. The
monotonicity is required on the interior `(0, 1/r̲)` where `g > 0`. Conclusion: market-clearing
tolls exist and the toll mechanism with them is optimal. -/
theorem corollary_2 (Ftil : MeasureTheory.Measure (ℝ × ℝ × ℝ)) (rlo rhi : ℝ)
    (g lam : ℝ → ℝ → ℝ) (hmod : TollCostModel Ftil rlo rhi g lam) (sA sB : ℝ)
    (hs : TwoDimSupply sA sB)
    (hg : ∀ p ∈ Set.Ioo 0 (1 / rlo) ×ˢ Set.Ioo 0 (1 / rlo), 0 < g p.1 p.2)
    (hgL : ∃ K : NNReal, LipschitzOnWith K (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare (1 / rlo)))
    (hlgL : ∃ K : NNReal,
      LipschitzOnWith K (fun p : ℝ × ℝ => lam p.1 p.2 * g p.1 p.2) (typeSquare (1 / rlo)))
    (hAHA : AntiHazardShape (fun w o => wAntiHazardA g lam w o) (Set.Ioo 0 (1 / rlo)))
    (hAHB : AntiHazardShape (fun w o => wAntiHazardB g lam o w) (Set.Ioo 0 (1 / rlo))) :
    ∃ cA cB : ℝ, IsMarketClearing (typeSquare (1 / rlo)) (densityMeasure (1 / rlo) g) sA sB cA cB ∧
      IsOptimalIn (Assumption2 (1 / rlo)) (typeSquare (1 / rlo)) (densityMeasure (1 / rlo) g) sA sB
        (fun q => lam q.1 q.2) 0 (tollMech cA cB) := by sorry

end ScreeningTollsDamages
