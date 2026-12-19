-- Prove2me | Theorems.hex_09.hex_7d.Thm_CarbonPricingTraffic_section_5_emission_slope_monotone_support
-- name    : CarbonPricingTraffic.section_5_emission_slope_monotone_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:41:59.999438+00:00
-- url     : https://prove2.me/theorems/097d9be1-9e93-5195-88ad-703efd4794a3
-- title:
--   Emission slope steepens as the support grows (weighted parallel-axis identity)
-- statement:
--   On parallel roads with affine travel times $a_pz+b_p$ ($a_p>0$) and emission factors $g_p$, the emission curve on a price interval with fixed set of used roads $S$ (an edge state of Section 5) is affine with slope $-V(S)$, where
--   $$\bar g_S=\frac{\sum_{p\in S}g_p/a_p}{\sum_{p\in S}1/a_p},\qquad V(S)=\sum_{p\in S}\frac{(g_p-\bar g_S)^2}{a_p}$$
--   (see the emission-slope theorem for parallel affine roads). This theorem controls how $V$ depends on $S$. Let $\iota$ be any index set, $a_p>0$ and $g_p$ real numbers, and $S\subseteq S'$ finite sets with $S$ nonempty. Then:
--
--   1. **(parallel-axis identity)** for every real $c$,
--   $$\sum_{p\in S}\frac{(g_p-c)^2}{a_p}=V(S)+(c-\bar g_S)^2\sum_{p\in S}\frac1{a_p},$$
--   so $\bar g_S$ minimizes $c\mapsto\sum_{p\in S}(g_p-c)^2/a_p$;
--   2. **(monotonicity)** $V(S)\le V(S')$.
--
--   Consequently, when roads *leave* the support as the price rises (typically the most polluting ones), the emission slope $-V$ flattens and the emission curve bends upward: a convex kink. When a road *enters* the support (typically a clean but slow one), the slope steepens: a concave kink. This explains when the convex emission curves observed in Section 6.2 occur, and how the non-convex example arises.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5, pp. 28-30 (edge states, Lemmas 5.3-5.4, interpolation (14)); Section 6.2, p. 36 (convex emission curves)

import Mathlib

namespace CarbonPricingTraffic

/-- **The emission slope on parallel affine roads steepens when the support grows** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5,
pp. 28–30, edge states and interpolation (14); Section 6.2, p. 36, convexity of the emission curve).
On an edge state with set of used parallel roads `S`, the emission curve has slope
`−V(S)` with `V(S) = ∑_{p∈S} (g_p − ḡ_S)²/a_p` and `ḡ_S = (∑_{p∈S} g_p/a_p)/(∑_{p∈S} 1/a_p)`.
For weights `a_p > 0`:
1. (parallel-axis identity) `∑_{p∈S} (g_p − c)²/a_p = V(S) + (c − ḡ_S)² ∑_{p∈S} 1/a_p` for every `c`,
   so `ḡ_S` minimizes `c ↦ ∑_{p∈S} (g_p − c)²/a_p`;
2. (monotonicity) if `S ⊆ S'` with `S` nonempty, then `V(S) ≤ V(S')`. -/
theorem section_5_emission_slope_monotone_support {ι : Type} (a g : ι → ℝ) (ha : ∀ p, 0 < a p)
    (S S' : Finset ι) (hSS : S ⊆ S') (hS : S.Nonempty) :
    let gbar : Finset ι → ℝ := fun T => (∑ p ∈ T, g p / a p) / ∑ p ∈ T, 1 / a p
    let V : Finset ι → ℝ := fun T => ∑ p ∈ T, (g p - gbar T) ^ 2 / a p
    (∀ c : ℝ, ∑ p ∈ S, (g p - c) ^ 2 / a p = V S + (c - gbar S) ^ 2 * ∑ p ∈ S, 1 / a p) ∧
    V S ≤ V S' := by sorry

end CarbonPricingTraffic
