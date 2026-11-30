-- Prove2me | Theorems.hex_25.hex_de.Thm_FoundationsML_ModelSelection_square_loss_excess_error_bound
-- name    : FoundationsML.ModelSelection.square_loss_excess_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:32:20.754079+00:00
-- url     : https://prove2.me/theorems/25de6f70-9ff4-488c-8f5c-b1ed275fece7
-- title:
--   Square loss: $R(h)-R^*\le[L_\Phi(h)-L^*_\Phi]^{1/2}$ (Exercise 4.2)
-- statement:
--   Excess-error bound for the square loss (Exercise 4.2).
--
--   Let $\Phi(u)=(1+u)^2$. Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, and let $h^*=\eta-\tfrac12$ be the Bayes scoring function with error $R^*$. Let $h^*_\Phi:X\to\mathbb R$ be a measurable pointwise minimizer of $L_\Phi(x,v)=\eta(x)\Phi(-v)+(1-\eta(x))\Phi(v)$ with finite expected loss $L^*_\Phi$. Then for every measurable $h:X\to\mathbb R$ with finite expected $\Phi$-loss $L_\Phi(h)$,
--   $$R(h)-R^*\le\Big[L_\Phi(h)-L^*_\Phi\Big]^{1/2}.$$
--
--   This is the conclusion of Exercise 4.2: the statement of Theorem 4.7 holds for the square loss with $s=2$ and $c=\tfrac12$. The square loss is not monotone, so Theorem 4.7 as stated in the book does not apply literally. The result follows from its strengthening `convex_surrogate_bound_of_zero_le`, which needs only $\Phi(0)\le\Phi(w)$ for $w\ge0$.
--
--   **Formalization Note.** The power $1/2$ is a real power (`rpow`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.9, Exercise 4.2, p. 78

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Exercise 4.2 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 78): for the square loss `Φ(u) = (1 + u)^2`, `R(h) − R* ≤ (L_Φ(h) − L*_Φ)^{1/2}`. -/
theorem square_loss_excess_error_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η (fun t => (1 + t) ^ 2) x (hΦstar x) ≤
      PhiLossPointwise η (fun t => (1 + t) ^ 2) x u)
    (hΦstar_int : Integrable
      (fun x => PhiLossPointwise η (fun t => (1 + t) ^ 2) x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => (1 + t) ^ 2) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      (ExpectedPhiLoss DX η (fun t => (1 + t) ^ 2) h -
        ExpectedPhiLoss DX η (fun t => (1 + t) ^ 2) hΦstar) ^ (1 / 2 : ℝ) := by sorry

end FoundationsML.ModelSelection
