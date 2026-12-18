-- Prove2me | Theorems.hex_47.hex_db.Thm_PriorAgnosticAgg_lemma_3_3
-- name    : PriorAgnosticAgg.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:29:21.779481+00:00
-- url     : https://prove2.me/theorems/47dba26d-fd43-59f9-b372-cc0ac0c97f6f
-- title:
--   Lemma 3.3 — reduction to binary signals for conditionally independent structures
-- statement:
--   Fix a state space $\Theta = \{\theta_1, \theta_2\}$ with $0 \le \theta_1 \le \theta_2 \le 1$. For every Borel-measurable aggregation function $f$,
--   $$\sup_{\pi \in \Pi_{CI}} L(f \mid \Theta, \pi) \le \sup_{\pi \in \Pi_{CI}:\ |\mathrm{supp}(\pi_i)| \le 2,\ i = 1,2} L(f \mid \Theta, \pi),$$
--   where both suprema range over all priors on $\Theta$ and all conditionally independent information structures on $\Theta$ (on arbitrary signal spaces), the right one only over those in which each expert's signal is carried by at most two points.
--
--   Differences from the source:
--   - reading: any aggregation function f → any Borel-measurable aggregation function f (Measurable (uncurry f)); reason: on general signal spaces the source's expectation L(f | Θ, π) is defined only for measurable f; excluded cases: non-measurable f, for which the source statement has no meaning
--   - encoding: state space Θ = {θ₁, θ₂} ⊂ [0,1] with θ₁ ≤ θ₂, prior λ, information structure π ∈ Δ(Θ × S₁ × S₂) on unspecified signal spaces → states indexed by Bool (false ↦ θ₁, true ↦ θ₂) with 0 ≤ θ₁ ≤ θ₂ ≤ 1, π a probability measure on Bool × S₁ × S₂ (prior = its Bool-marginal) over arbitrary measurable signal spaces S₁, S₂ in a universe u; reason: Lean convention; every source instance is one of these and conversely (θ₁ = θ₂ allowed in both)
--   - encoding: reports x_i(s_i) = Pr_π[ω = 1 | s_i] and benchmark f^Bayes(x(s)) = Pr_π[ω = 1 | s₁, s₂] → x_i = E_π[θ | s_i] and f^Bayes = E_π[θ | s₁, s₂], Mathlib conditional expectations with respect to σ(s_i) and σ(s₁, s₂); reason: given θ the outcome is Bern(θ), so Pr[ω = 1 | ·] = E[θ | ·] (the source uses this, eq. (11), p. 27); versions differ only on null sets, which changes no expectation
--   - encoding: L(f | Θ, π) = E_{(θ,s)∼π, ω∼Bern(θ)}[(f(x(s)) − ω)² − (f^Bayes(x(s)) − ω)²] → the inner expectation over ω ∼ Bern(θ) is written out as θ(y − 1)² + (1 − θ)y² and the outer one is the Bochner integral against π; reason: the expectation of a function of a Bernoulli variable; same value
--   - encoding: aggregation function f : [0,1]² → [0,1] → f : ℝ → ℝ → ℝ with f([0,1]²) ⊆ [0,1] (IsAggFn); values off [0,1]² are unconstrained; reason: reports lie in [0,1] almost surely, so values off the square never affect a regret; every source f extends to such a map
--   - encoding: |supp(π_i)| ≤ 2 for i ∈ [2] → TwoSignals: for each expert a finite set of at most two signals has (outer) probability one; reason: the marginal of each signal is supported on at most two points; same structures
--   - encoding: Reg_Π[f] = sup over Θ ⊂ [0,1]² and π ∈ Π of L(f | Θ, π) (and inf_f of it) → an EReal supremum over all instances (θ₁, θ₂, S₁, S₂, π) in the class (Reg / RegCI / RegBO / RegGen), and an EReal infimum over the subtype of aggregation functions; reason: EReal makes the supremum and infimum total; the indexing set is nonempty, so no junk value arises
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Lemma 3.3, p. 10

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u

namespace PriorAgnosticAgg

open MeasureTheory

/-- Lemma 3.3 (reduction to binary signals), arXiv:2604.24517v2, p. 10: fix a state space
`Θ = {θ₁, θ₂}`; for every aggregation function `f`, the supremum of `L(f | Θ, π)` over all conditionally
independent information structures on `Θ` (priors free, arbitrary signal spaces) is at most the
supremum over those in which each expert's signal takes at most two values.
Borel measurability of `f` is the condition under which the source's expectation is defined. -/
theorem lemma_3_3 (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (θ₁ θ₂ : ℝ) :
    Reg.{u} f (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂ ∧ I.TwoSignals) := by sorry

end PriorAgnosticAgg
