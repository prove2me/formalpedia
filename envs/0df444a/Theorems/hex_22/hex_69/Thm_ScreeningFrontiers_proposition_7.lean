-- Prove2me | Theorems.hex_22.hex_69.Thm_ScreeningFrontiers_proposition_7
-- name    : ScreeningFrontiers.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:54.10249+00:00
-- url     : https://prove2.me/theorems/2269ae65-4042-5930-93e8-0b5535243535
-- title:
--   Proposition 7 — under increasing dispersion a nonrefundable posted price is optimal
-- statement:
--   Sequential screening with ex ante types (admissible distribution), ex post values $\theta|t$ with a conditional density on $\Theta\subseteq(0,\infty)$, finite mean, FOSD-increasing in $t$. If $\log\theta|t\preceq_{disp}\log\theta|t'$ for all $t<t'$, then for every redistributive welfare weight some nonrefundable posted price is optimal among all direct dynamic mechanisms satisfying second-period IC, first-period IC and first-period IR.
--
--   Differences from the source:
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - reading: θ | t with conditional density g(θ|t); log θ → κ t absolutely continuous, concentrated on Θ ⊆ (0,∞), with finite mean; reason: p. 34 assumes g; log θ needs θ > 0; expected utilities need a finite mean
--   - reading: the objective (unspecified in Proposition 7) → the main model's E[λ(t)U(t)] + E[p] for every redistributive λ; reason: p. 36: "Proposition 7 holds for all type distributions of t and all redistributive welfare weights"
--   - encoding: dispersive order for q < q′ ∈ [0,1] → conditional quantiles at levels 0 < q < q′ < 1; reason: the endpoint levels are limits
--   - encoding: measurable mechanisms → jointly measurable (q,p) with finite expectations; reason: makes the constraints and objective well defined
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Proposition 7, p. 35

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_63.hex_ab.Def_ScreeningFrontiers_SequentialScreening

open MeasureTheory Set ProbabilityTheory

namespace ScreeningFrontiers

/-- **Proposition 7** (arXiv:2602.20087v2, Proposition 7, p. 35). Under increasing dispersion, a
nonrefundable posted price is optimal.

Setting (Section 5.3, pp. 34–35): ex ante types `t ∈ [t̲, t̄]` with an admissible distribution; the
ex post value `θ` given `t` has law `κ t` with a conditional density, concentrated on the ex post
type space `Θ ⊆ (0, ∞)` (so `log θ` is defined), with finite mean, and FOSD-increasing in `t`. A
mechanism is a direct dynamic mechanism satisfying second-period IC, first-period IC and
first-period IR; the objective is the main model's `E[λ(t)U(t)] + E[p]` (p. 36) for every
redistributive welfare weight. Conclusion: some nonrefundable posted price is optimal among all
such mechanisms. -/
theorem proposition_7 (tl th : ℝ) (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam)
    (Θ : Set ℝ) (hΘm : MeasurableSet Θ) (hΘ : Θ ⊆ Ioi 0)
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (hκΘ : ∀ t ∈ Icc tl th, κ t Θᶜ = 0)
    (hκac : ∀ t ∈ Icc tl th, κ t ≪ volume)
    (hκint : ∀ t ∈ Icc tl th, Integrable (fun θ : ℝ => θ) (κ t))
    (hfosd : ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t ≤ t' → ∀ θ, κ t' (Iic θ) ≤ κ t (Iic θ))
    (hdisp : IncreasingDispersion (Icc tl th) κ) :
    ∃ m : DynMech, IsNonrefundablePostedPrice (Icc tl th) m ∧
      DynFeasible (Icc tl th) Θ κ (densityMeasure tl th f) m ∧
      ∀ m' : DynMech, DynFeasible (Icc tl th) Θ κ (densityMeasure tl th f) m' →
        dynObjective κ (densityMeasure tl th f) lam m' ≤ dynObjective κ (densityMeasure tl th f) lam m := by sorry

end ScreeningFrontiers
