-- Prove2me | Theorems.hex_17.hex_8c.Thm_CarbonPricingTraffic_corollary_3_1
-- name    : CarbonPricingTraffic.corollary_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:16.945627+00:00
-- url     : https://prove2.me/theorems/178c3b2f-8ee0-59de-a431-825716325f09
-- title:
--   Corollary 3.1 — one externality class: every feasible budget is strictly implementable, with an explicit price threshold
-- statement:
--   Assume $|J|=1$, travel times continuous on $F$ and constant externality factors $g_{i,p}\ge0$. Then (1) every feasible budget $B\ge0$ is strictly implementable, and (2) for every $\lambda\ge0$ with $\lambda>(\bar\tau_i-\underline\tau_i)/(g^\circ_i-g^*_i)$ for all $i\in I$ (the term being $0$ if $g^\circ_i=\infty$), every $x\in\mathrm{WE}(\lambda)$ respects the minimal feasible budget: $G(x)\le G(y)$ for all $y\in F$, where $\bar\tau_i=\sup_{x\in F,p\in P_i}\tau_{i,p}(x)$, $\underline\tau_i=\inf_{x\in F,p\in P_i}\tau_{i,p}(x)$, $g^*_i=\min_p g_{i,p}$ and $g^\circ_i$ is the second-smallest externality factor of $i$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: externality functions g_{i,p} constant (no sign stated in Corollary 3.1) → constant factors g0 ≥ 0; reason: Section 2's model has g ≥ 0; Corollary 3.1 is derived from Theorem 3.3, which needs it
--   - encoding: |J| = 1 with constant externality factors g_{i,p} → J = Unit, Inst.single g0 with scalar price t; reason: Lean convention for a single externality class; same instances
--   - reading: for all λ > max_{i ∈ I} (τ̄_i − τ_i)/(g°_i − g*_i) → for all t ≥ 0 with cor31Term i < t for every i; reason: equivalent for nonempty I (every term is ≥ 0); prices lie in ℝ_{≥0}, which fixes the meaning for empty I
--   - reading: x respects the minimal feasible budget → G(x) ≤ G(y) for every y ∈ F; reason: the minimal feasible budget of one class is min_{y∈F} G(y); for x ∈ F this is G(x) = min G
--   - encoding: sup/inf/min of τ and g → real sSup/sInf (tauSup, tauInf, gStar, gCirc); reason: attained on compact nonempty or finite nonempty sets under the hypotheses
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.1, p. 13

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold

namespace CarbonPricingTraffic

/-- **Corollary 3.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Corollary 3.1, p. 13). Assume `|J| = 1`, the travel times are
continuous and all externality functions are constant. Then every feasible budget is strictly
implementable. More specifically, every `x ∈ WE(λ)` respects the minimal feasible budget for all
`λ > max_{i ∈ I} (τ̄_i − τ_i)/(g°_i − g*_i)`.

**Formalization Note.** One externality class is `J = Unit` (`Inst.single g0`, scalar price `t`);
`g0 (i,p) ≥ 0` (Section 2). The threshold term is `cor31Term` (`0` when `g°_i = ∞`), and
"`λ > max_i term_i`" is `∀ i, term_i < λ` together with `λ ≥ 0` (prices lie in `ℝ_{≥0}`; this
only matters when `I` is empty). "Respects the minimal feasible budget" is
`G(x) ≤ G(y)` for every `y ∈ F`, i.e. `G(x) = min_{y ∈ F} G(y)`. -/
theorem corollary_3_1 (N : Inst) (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    (∀ B : Unit → ℝ, N.BudgetFeasible (N.single g0) B →
        N.StrictlyImplementable τ (N.single g0) B) ∧
    ∀ t : ℝ, 0 ≤ t → (∀ i, Inst.cor31Term τ g0 i < t) →
      ∀ x ∈ N.WE1 τ g0 t, ∀ y ∈ N.feasible, N.G1 g0 x ≤ N.G1 g0 y := by sorry

end CarbonPricingTraffic
