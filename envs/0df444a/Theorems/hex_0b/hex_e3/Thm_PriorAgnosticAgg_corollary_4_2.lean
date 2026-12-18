-- Prove2me | Theorems.hex_0b.hex_e3.Thm_PriorAgnosticAgg_corollary_4_2
-- name    : PriorAgnosticAgg.corollary_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:13.79883+00:00
-- url     : https://prove2.me/theorems/0be3247e-c1ad-5d9a-8e12-9c9e28a9159a
-- title:
--   Corollary 4.2 — general structures: inf_f Reg_Π[f] = 1/4, attained by f ≡ 1/2
-- statement:
--   For general information structures and an unknown state space, the minimax regret is $\inf_f \mathrm{Reg}_\Pi[f] = 1/4$, the infimum over all aggregation functions $f : [0,1]^2 \to [0,1]$, and the constant aggregation function $f \equiv 1/2$ achieves $\mathrm{Reg}_\Pi[f] = 1/4$. The supremum defining $\mathrm{Reg}_\Pi$ ranges over all state spaces $0 \le \theta_1 \le \theta_2 \le 1$, all priors and all information structures on arbitrary signal spaces.
--
--   Differences from the source:
--   - encoding: state space Θ = {θ₁, θ₂} ⊂ [0,1] with θ₁ ≤ θ₂, prior λ, information structure π ∈ Δ(Θ × S₁ × S₂) on unspecified signal spaces → states indexed by Bool (false ↦ θ₁, true ↦ θ₂) with 0 ≤ θ₁ ≤ θ₂ ≤ 1, π a probability measure on Bool × S₁ × S₂ (prior = its Bool-marginal) over arbitrary measurable signal spaces S₁, S₂ in a universe u; reason: Lean convention; every source instance is one of these and conversely (θ₁ = θ₂ allowed in both)
--   - encoding: reports x_i(s_i) = Pr_π[ω = 1 | s_i] and benchmark f^Bayes(x(s)) = Pr_π[ω = 1 | s₁, s₂] → x_i = E_π[θ | s_i] and f^Bayes = E_π[θ | s₁, s₂], Mathlib conditional expectations with respect to σ(s_i) and σ(s₁, s₂); reason: given θ the outcome is Bern(θ), so Pr[ω = 1 | ·] = E[θ | ·] (the source uses this, eq. (11), p. 27); versions differ only on null sets, which changes no expectation
--   - encoding: L(f | Θ, π) = E_{(θ,s)∼π, ω∼Bern(θ)}[(f(x(s)) − ω)² − (f^Bayes(x(s)) − ω)²] → the inner expectation over ω ∼ Bern(θ) is written out as θ(y − 1)² + (1 − θ)y² and the outer one is the Bochner integral against π; reason: the expectation of a function of a Bernoulli variable; same value
--   - encoding: aggregation function f : [0,1]² → [0,1] → f : ℝ → ℝ → ℝ with f([0,1]²) ⊆ [0,1] (IsAggFn); values off [0,1]² are unconstrained; reason: reports lie in [0,1] almost surely, so values off the square never affect a regret; every source f extends to such a map
--   - encoding: Reg_Π[f] = sup over Θ ⊂ [0,1]² and π ∈ Π of L(f | Θ, π) (and inf_f of it) → an EReal supremum over all instances (θ₁, θ₂, S₁, S₂, π) in the class (Reg / RegCI / RegBO / RegGen), and an EReal infimum over the subtype of aggregation functions; reason: EReal makes the supremum and infimum total; the indexing set is nonempty, so no junk value arises
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Corollary 4.2, p. 19

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u

namespace PriorAgnosticAgg

/-- Corollary 4.2, arXiv:2604.24517v2, p. 19: for general information structures (unknown state space),
`inf_f Reg_Π[f] = 1/4`, and the constant aggregation function `f ≡ 1/2` achieves `Reg_Π[f] = 1/4`. -/
theorem corollary_4_2 :
    (⨅ f : {f : ℝ → ℝ → ℝ // IsAggFn f}, RegGen.{u} f.1) = ((1 / 4 : ℝ) : EReal) ∧
      RegGen.{u} (fun _ _ => 1 / 2) = ((1 / 4 : ℝ) : EReal) := by sorry

end PriorAgnosticAgg
