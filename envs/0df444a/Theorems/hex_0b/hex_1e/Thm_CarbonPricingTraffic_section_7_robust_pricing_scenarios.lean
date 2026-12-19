-- Prove2me | Theorems.hex_0b.hex_1e.Thm_CarbonPricingTraffic_section_7_robust_pricing_scenarios
-- name    : CarbonPricingTraffic.section_7_robust_pricing_scenarios
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:01:10.455762+00:00
-- url     : https://prove2.me/theorems/0b1ebdee-888d-536f-a6f1-b776570b718d
-- title:
--   Robust carbon prices across demand and network scenarios
-- statement:
--   The conclusion asks for pricing rules that are robust to equilibrium selection and to uncertain parameters, and it mentions calibrating demand. This theorem extends robust pricing from uncertain travel times on a fixed network to scenarios that may differ in their commodities, demands, paths, travel times and emissions.
--
--   Let $S$ be a finite set of scenarios. Scenario $s$ is an instance $N_s$ with feasible flows $F_s$, travel times $\tau_s$ that are continuous and monotone on $F_s$,
--   $$\bigl\langle\tau_s(x)-\tau_s(y),\,x-y\bigr\rangle\ge0\qquad(x,y\in F_s),$$
--   constant emission factors $g_{s,p}\ge0$, and an emission budget $B_s$ that is strictly feasible in that scenario: some $y\in F_s$ has $G_s(y)<B_s$. Then there is a single price $t_0\ge0$ such that for every price $t\ge t_0$ and every scenario $s$:
--
--   1. a Wardrop equilibrium exists, $WE_s(t)\neq\emptyset$;
--   2. every equilibrium respects the budget: $G_s(x)\le B_s$ for all $x\in WE_s(t)$.
--
--   A regulator who does not know which demand pattern, network condition or emission profile will materialize can therefore choose one carbon price that meets every scenario's target. Any higher price also works, independently of which equilibrium the traffic selects.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (robust pricing rules; demand calibration); builds on Theorem 4.2, p. 24, and Lemma 4.1, p. 25 via the robust-pricing theorem

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Robust carbon prices under demand and network uncertainty** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "pricing rules that
are robust to equilibrium selection and to uncertain travel-time and emission parameters", and
"observed demand elasticities"; extends the robust-pricing result from a fixed instance to scenario
instances). Consider finitely many scenarios `s ∈ S`, each an instance `N_s` (with its own
commodities, paths and demands) with continuous monotone travel times `τ_s`, constant nonnegative
emission factors `g_s` and a budget `B_s` that is strictly feasible in that scenario. Then there is
one price `t₀ ≥ 0` such that every price `t ≥ t₀` works in every scenario regardless of equilibrium
selection: `WE_s(t)` is nonempty and every `x ∈ WE_s(t)` satisfies `G_s(x) ≤ B_s`. -/
theorem section_7_robust_pricing_scenarios {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (hτ : ∀ s, ContinuousOn (τ s) (N s).feasible)
    (hmon : ∀ s, ∀ x ∈ (N s).feasible, ∀ y ∈ (N s).feasible,
      0 ≤ ∑ ip, (τ s x ip - τ s y ip) * (x ip - y ip))
    (g : ∀ s, (N s).Path → ℝ) (hg : ∀ s ip, 0 ≤ g s ip) (B : S → ℝ)
    (hB : ∀ s, ∃ y ∈ (N s).feasible, (N s).G1 (g s) y < B s) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ s : S,
      ((N s).WE1 (τ s) (g s) t).Nonempty ∧ ∀ x ∈ (N s).WE1 (τ s) (g s) t, (N s).G1 (g s) x ≤ B s := by sorry

end CarbonPricingTraffic
