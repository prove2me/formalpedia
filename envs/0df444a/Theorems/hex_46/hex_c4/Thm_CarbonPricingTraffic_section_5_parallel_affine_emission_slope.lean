-- Prove2me | Theorems.hex_46.hex_c4.Thm_CarbonPricingTraffic_section_5_parallel_affine_emission_slope
-- name    : CarbonPricingTraffic.section_5_parallel_affine_emission_slope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:24:52.376635+00:00
-- url     : https://prove2.me/theorems/46c48bdf-020e-583c-8073-742993267b26
-- title:
--   Parallel affine roads: emission slope is minus a weighted variance
-- statement:
--   This theorem makes the interpolation formula (14) of Section 5 explicit for a network of parallel roads with affine travel times. It identifies the slope of the emission curve.
--
--   One commodity with demand $D>0$ chooses among $n+1$ parallel roads $p$. Road $p$ has travel time $a_pz+b_p$ at load $z$, with $a_p>0$, and a constant emission factor $g_p$. The priced cost of road $p$ is $a_px_p+b_p+\lambda g_p$, and $G(x)=\sum_pg_px_p$.
--
--   Let $x\in\mathrm{WE}(\lambda)$ and $x'\in\mathrm{WE}(\lambda')$ be Wardrop equilibria that **use the same set of roads** $S$, i.e. $x_p>0\iff p\in S\iff x'_p>0$. Define the $1/a$-weighted mean emission factor on $S$:
--   $$\bar g=\frac{\sum_{p\in S}g_p/a_p}{\sum_{p\in S}1/a_p}.$$
--   Then:
--
--   1. for every used road $p\in S$,
--   $$x'_p=x_p-(\lambda'-\lambda)\,\frac{g_p-\bar g}{a_p};$$
--   2. the total emission changes by
--   $$G(x')=G(x)-(\lambda'-\lambda)\sum_{p\in S}\frac{(g_p-\bar g)^2}{a_p}.$$
--
--   So on a price interval with a fixed edge state (Lemmas 5.3 and 5.4), the equilibrium flow is affine in $\lambda$. The emission curve is affine with slope equal to minus a weighted variance of the emission factors of the used roads. Its nonpositivity is the monotonicity of Lemma 4.1. The convex shape observed in Section 6.2 corresponds to this variance shrinking as the price rises and polluting roads drop out. When a clean road *enters* the support, the variance can grow and the emission curve bends down instead, which gives non-convex emission curves.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5, pp. 28-30 (Lemma 5.3, Lemma 5.4 and the interpolation (14)); Section 6.2, p. 36 (shape of the emission curve)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **On a fixed support, the equilibrium curve of parallel affine roads is affine; the emission
slope is minus a weighted variance** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 5, pp. 28–30: Lemmas 5.3 and 5.4 and the interpolation
(14) — on the price interval `Λ(S)` of an edge state, equilibria depend affinely on `λ`; and
Section 6.2, p. 36, on the shape of the emission curve). One commodity with demand `D > 0` chooses
among `n + 1` parallel roads with affine travel times `a_p z + b_p` (`a_p > 0`) and constant emission
factors `g_p`. Let `x ∈ WE(λ)` and `x' ∈ WE(λ')` be equilibria with the same set `S` of used roads, and
let `ḡ = (∑_{p∈S} g_p/a_p) / (∑_{p∈S} 1/a_p)` be the `1/a`-weighted mean emission factor on `S`.
Then `x'_p = x_p − (λ' − λ)(g_p − ḡ)/a_p` for every `p ∈ S`, and
`G(x') = G(x) − (λ' − λ) ∑_{p∈S} (g_p − ḡ)²/a_p`. -/
theorem section_5_parallel_affine_emission_slope (n : ℕ) (D : ℝ) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin (n + 1), d := fun _ => D, d_pos := fun _ => hD }
    ∀ (a b g0 : N.Path → ℝ), (∀ p, 0 < a p) →
    let τ : N.Flow → N.Flow := fun x p => a p * x p + b p
    ∀ (S : Finset N.Path) (l l' : ℝ) (x x' : N.Flow),
      x ∈ N.WE1 τ g0 l → x' ∈ N.WE1 τ g0 l' →
      (∀ p, p ∈ S ↔ 0 < x p) → (∀ p, p ∈ S ↔ 0 < x' p) →
      let gbar := (∑ p ∈ S, g0 p / a p) / ∑ p ∈ S, 1 / a p
      (∀ p ∈ S, x' p = x p - (l' - l) * (g0 p - gbar) / a p) ∧
      N.G1 g0 x' = N.G1 g0 x - (l' - l) * ∑ p ∈ S, (g0 p - gbar) ^ 2 / a p := by sorry

end CarbonPricingTraffic
