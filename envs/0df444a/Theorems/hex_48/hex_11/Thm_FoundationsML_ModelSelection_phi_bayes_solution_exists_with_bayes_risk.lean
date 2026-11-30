-- Prove2me | Theorems.hex_48.hex_11.Thm_FoundationsML_ModelSelection_phi_bayes_solution_exists_with_bayes_risk
-- name    : FoundationsML.ModelSelection.phi_bayes_solution_exists_with_bayes_risk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:28:13.021908+00:00
-- url     : https://prove2.me/theorems/48114ec1-30ed-57c7-8b3b-c47019ea5520
-- title:
--   Prop. 4.6: a measurable $h^*_\Phi$ exists and $R(h^*_\Phi)=R^*$
-- statement:
--   A measurable $\Phi$-Bayes solution exists and attains the Bayes error (Proposition 4.6).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and let $\eta:\mathcal X\to(0,1)$ be measurable. Let $\Phi:\mathbb R\to\mathbb R$ be convex and non-decreasing, differentiable at $0$ with $\Phi'(0)>0$. Assume that for each $t\in(0,1)$ the function $u\mapsto t\Phi(-u)+(1-t)\Phi(u)$ attains its minimum. Then there is a measurable function $h^*_\Phi:\mathcal X\to\mathbb R$ such that:
--
--   1. $h^*_\Phi(x)$ minimizes $u\mapsto L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ for every $x$;
--   2. its classification risk equals the Bayes error, $$R(h^*_\Phi)=R(h^*)=R^*,$$ where $h^*(x)=\eta(x)-\frac12$ is the Bayes scoring function.
--
--   Proposition 4.6 states that "the minimizer of $\Phi$ defines the Bayes classifier". Its final claim is written as $\mathcal L^*_\Phi=R^*$, but what holds is $R(h^*_\Phi)=R^*$ (see the typo insight on this mission). This theorem gives that conclusion together with the existence of a measurable $h^*_\Phi$, combining `phi_bayes_solution_measurable_selection` and `phi_minimizer_bayes_risk`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, definition of h*_Phi and Proposition 4.6 (p. 75)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Proposition 4.6, corrected conclusion, with existence (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 75): for convex non-decreasing `Φ`
differentiable at `0` with `Φ'(0) > 0`, measurable `η` with values in `(0,1)`, and pointwise
minimizers existing, there is a measurable Φ-Bayes solution `h*_Φ`, and it attains the Bayes
error: `R(h*_Φ) = R*`. -/
theorem phi_bayes_solution_exists_with_bayes_risk {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Ioo (0 : ℝ) 1)
    (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (hmono : Monotone Φ)
    (d : ℝ) (hΦdiff : HasDerivAt Φ d 0) (hd : 0 < d)
    (hex : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u : ℝ, ∀ v : ℝ,
      t * Φ (-u) + (1 - t) * Φ u ≤ t * Φ (-v) + (1 - t) * Φ v) :
    ∃ g : X → ℝ, Measurable g ∧
      (∀ x u, PhiLossPointwise η Φ x (g x) ≤ PhiLossPointwise η Φ x u) ∧
      ScoringRisk DX η g = ScoringRisk DX η (BayesScore η) := by sorry

end FoundationsML.ModelSelection
