-- Prove2me | Theorems.hex_41.hex_e8.Thm_FoundationsML_ModelSelection_exp_loss_excess_error_bound
-- name    : FoundationsML.ModelSelection.exp_loss_excess_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:56.323744+00:00
-- url     : https://prove2.me/theorems/41e85945-90df-5c31-bc6b-8249cf96a0ff
-- title:
--   Exponential loss: $R(h)-R^*\le\sqrt2\,[L_\Phi(h)-L^*_\Phi]^{1/2}$
-- statement:
--   Excess-error bound for the exponential loss (Theorem 4.7 with $s=2$, $c=1/\sqrt2$).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, let $h^*=\eta-\tfrac12$ be the Bayes scoring function with error $R^*$, and let $\Phi(u)=e^u$. Let $h^*_\Phi:X\to\mathbb R$ be a measurable pointwise minimizer of the exponential loss $L_\Phi(x,v)=\eta(x)e^{-v}+(1-\eta(x))e^{v}$ with finite expected loss $L^*_\Phi=L_\Phi(h^*_\Phi)$. Then for every measurable $h:X\to\mathbb R$ with finite expected exponential loss $L_\Phi(h)$,
--   $$R(h)-R^*\le\sqrt2\,\Big[L_\Phi(h)-L^*_\Phi\Big]^{1/2}.$$
--
--   The excess classification error is thus controlled by the square root of the excess exponential loss, the loss minimized by AdaBoost. It is the exponential-loss instance of the list after Theorem 4.7.
--
--   **Formalization Note.** Hypotheses are those of `convex_surrogate_bound_v2` with $\Phi=\exp$; convexity and monotonicity of $\exp$ are proved. The power $1/2$ is a real power (`rpow`). A real-valued minimizer exists at $x$ only when $0<\eta(x)<1$, so the hypothesis on $h^*_\Phi$ implicitly requires $\eta$ to avoid $\{0,1\}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Theorem 4.7 (p. 76) with the exponential-loss constants s = 2, c = 1/sqrt 2 listed on p. 77

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 instantiated for the exponential loss `Φ(u) = exp(u)` (`s = 2`, `c = 1/√2`;
Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 77):
`R(h) − R* ≤ √2 (L_Φ(h) − L*_Φ)^{1/2}`. -/
theorem exp_loss_excess_error_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Real.exp x (hΦstar x) ≤
      PhiLossPointwise η Real.exp x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Real.exp x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      Real.sqrt 2 * (ExpectedPhiLoss DX η Real.exp h -
        ExpectedPhiLoss DX η Real.exp hΦstar) ^ (1 / 2 : ℝ) := by sorry

end FoundationsML.ModelSelection
