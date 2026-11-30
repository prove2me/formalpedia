-- Prove2me | Theorems.hex_34.hex_25.Thm_FoundationsML_ModelSelection_phi_minimizer_bayes_risk
-- name    : FoundationsML.ModelSelection.phi_minimizer_bayes_risk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:01:25.373415+00:00
-- url     : https://prove2.me/theorems/3425e214-494e-4cae-addb-8238ca2607d2
-- title:
--   The $\Phi$-loss minimizer attains the Bayes error: $R(h^*_\Phi)=R^*$ (Proposition 4.6)
-- statement:
--   The minimizer of a convex surrogate loss attains the Bayes error (consequence of Proposition 4.6).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, and let $h^*=\eta-\tfrac12$ be the Bayes scoring function with error $R^*=R(h^*)$. Let $\Phi:\mathbb R\to\mathbb R$ be convex and differentiable at $0$ with $\Phi'(0)>0$, and let $h^*_\Phi:X\to\mathbb R$ be measurable and satisfy, for every $x$,
--   $$h^*_\Phi(x)\in\operatorname*{argmin}_{v\in\mathbb R}\ \eta(x)\Phi(-v)+(1-\eta(x))\Phi(v).$$
--   Then
--   $$R(h^*_\Phi)=R^*.$$
--
--   Proposition 4.6 states that $h^*_\Phi$ "defines the Bayes classifier". This theorem makes that precise at the level of errors, for every measurable choice of real minimizer: no tie-breaking convention at $\eta(x)=\tfrac12$ is needed, because such points contribute nothing to the excess error. It is the statement that minimizing a convex surrogate with $\Phi'(0)>0$ is classification-calibrated.
--
--   **Formalization Note.** Errors are `ScoringRisk`, with the convention that $h$ predicts $+1$ iff $h(x)\ge0$. The minimizer is real-valued, so the book's extended choices $\pm\infty$ at $\eta(x)\in\{0,1\}$ are not covered. Monotonicity of $\Phi$ is not needed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Proposition 4.6 ('the minimizer of Phi defines the Bayes classifier'), p. 75, combined with Lemma 4.5, p. 74

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Consequence of Proposition 4.6 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, p. 75): a measurable real-valued pointwise minimizer `h*_Φ` of the
Φ-loss of a convex surrogate with `Φ'(0) > 0` attains the Bayes error, `R(h*_Φ) = R*`. -/
theorem phi_minimizer_bayes_risk {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hΦdiff : HasDerivAt Φ d 0)
    (hd : 0 < d) (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x v, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x v) :
    ScoringRisk DX η hΦstar = ScoringRisk DX η (BayesScore η) := by sorry

end FoundationsML.ModelSelection
