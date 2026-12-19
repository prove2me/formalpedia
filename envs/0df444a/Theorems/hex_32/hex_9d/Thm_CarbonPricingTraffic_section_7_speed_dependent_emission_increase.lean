-- Prove2me | Theorems.hex_32.hex_9d.Thm_CarbonPricingTraffic_section_7_speed_dependent_emission_increase
-- name    : CarbonPricingTraffic.section_7_speed_dependent_emission_increase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:06:23.726209+00:00
-- url     : https://prove2.me/theorems/329da36f-3fbe-5a9c-a739-740d5acfb5b8
-- title:
--   Speed-dependent emissions: a carbon price can raise total emission
-- statement:
--   Section 7 of the paper proposes calibrating the model with speed-dependent emission functions, to see which qualitative patterns persist. This example shows that one central pattern does not persist: total emission need not fall as the carbon price rises. Lemma 4.1 guarantees the fall for monotone travel times and flow-independent emission factors.
--
--   One commodity with demand $1$ chooses between two routes:
--
--   1. route $A$ has length $\ell_A=0$ and travel time $\tau_A(x)=2x_A$;
--   2. route $B$ has length $\ell_B=1$ and constant travel time $\tau_B(x)=1$.
--
--   The emission of a route depends on both distance and time:
--
--   $$
--   g_p(x)=\ell_p+2\,\tau_p(x).
--   $$
--
--   Under a carbon price $\lambda\ge0$, drivers face the priced cost $\tau_p(x)+\lambda g_p(x)$. The total emission is $G(x)=\sum_p g_p(x)\,x_p$, and the driven distance is $L(x)=\sum_p\ell_p x_p$. The theorem states:
--
--   1. the travel times are monotone: $\sum_p(\tau_p(x)-\tau_p(y))(x_p-y_p)\ge0$ for all $x,y$;
--   2. for every $\lambda\ge0$, the Wardrop equilibrium is unique and given by
--
--   $$
--   x_A=\frac{1+3\lambda}{2+4\lambda},\qquad x_B=\frac{1+\lambda}{2+4\lambda};
--   $$
--
--   3. at $\lambda=0$ every equilibrium has $G=5/2$ and $L=1/2$;
--   4. at $\lambda=1/2$ every equilibrium has $G=43/16>5/2$ and $L=3/8<1/2$.
--
--   The carbon price shifts traffic onto the short but congestible route $A$. The driven distance falls, but the extra congestion raises the time-dependent part of the emissions by more. Total emission therefore rises.
--
--
--   **Citation note.** The page reference in the Lean docstring is off; the correct reference is Lemma 4.1 (p. 25, of arXiv:2508.09280v2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: calibrating with speed-dependent emission functions; contrast with Lemma 4.1 (p. 25, monotonicity of total externality in the price)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A carbon price can raise total emissions when emissions are speed-dependent**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, p. 40, speed-dependent emission functions; contrast with
Lemma 4.1, p. 16). One commodity of demand `1` chooses between route `A` (length `0`, travel
time `2 x_A`) and route `B` (length `1`, travel time `1`); the emission of a route is
`g = ℓ + 2 τ`. The travel times are monotone, the equilibrium at every carbon price `λ ≥ 0` is
unique, `x_A = (1 + 3λ)/(2 + 4λ)`, and raising the price from `0` to `1/2` lowers the driven
distance from `1/2` to `3/8` but raises the total emission from `5/2` to `43/16`. -/
theorem section_7_speed_dependent_emission_increase :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then 2 * x ⟨(), 0⟩ else 1
    let ℓ : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g : Unit → N.Flow → N.Flow := fun _ x ip => ℓ ip + 2 * τ x ip
    (∀ x y : N.Flow, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : N.Flow, x ∈ N.WE τ g (fun _ => t) ↔
        x ⟨(), 0⟩ = (1 + 3 * t) / (2 + 4 * t) ∧ x ⟨(), 1⟩ = (1 + t) / (2 + 4 * t)) ∧
    (∀ x ∈ N.WE τ g (fun _ => 0), N.totalExt g () x = 5 / 2 ∧ N.G1 ℓ x = 1 / 2) ∧
    (∀ x ∈ N.WE τ g (fun _ => 1 / 2), N.totalExt g () x = 43 / 16 ∧ N.G1 ℓ x = 3 / 8) := by sorry

end CarbonPricingTraffic
