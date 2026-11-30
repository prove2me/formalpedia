-- Prove2me | Theorems.hex_2d.hex_0c.Thm_FoundationsML_ModelSelection_psi_transform_bounds_attained
-- name    : FoundationsML.ModelSelection.psi_transform_bounds_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:31:30.164402+00:00
-- url     : https://prove2.me/theorems/2d0c8ea6-1a19-5340-99fe-0709327a3a48
-- title:
--   The $\psi$-transform bounds for the exponential and logistic losses are attained
-- statement:
--   The comparison inequalities `exp_loss_psi_transform_excess_bound` and `logistic_loss_psi_transform_excess_bound` cannot be improved: for every value of the excess error they hold with equality for some distribution.
--
--   Fix $\theta\in[0,1]$. Let $\mathcal X=\{\ast\}$ be a one-point space with the Dirac distribution, the conditional probability $\eta\equiv\frac{1-\theta}{2}$, and the scoring function $h\equiv0$, which predicts $+1$. Then:
--
--   1. the excess classification error is $R(h)-R^*=\theta$;
--   2. the excess exponential risk is $\mathcal L_{\exp}(h)-\mathbb E[2\sqrt{\eta(1-\eta)}]=1-\sqrt{1-\theta^2}$;
--   3. the excess logistic risk is $$\mathcal L_{\log}(h)-\mathbb E[H_2(\eta)]=\frac{(1+\theta)\ln(1+\theta)+(1-\theta)\ln(1-\theta)}{2\ln2}=1-H_2\Big(\frac{1+\theta}{2}\Big).$$
--
--   So, as functions of $\theta=R(h)-R^*$, the bounds $\psi_{\exp}(\theta)\le\Delta_{\exp}$ and $\psi_{\log}(\theta)\le\Delta_{\log}$ are equalities for this distribution. No better function of the excess surrogate risk can bound the excess error, which shows that these $\psi$-transform refinements of Theorem 4.7 are optimal.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76); optimality of the psi-transform: Bartlett, Jordan, McAuliffe, JASA 2006, Theorem 1(3)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The ψ-transform comparison inequalities for the exponential and logistic losses are attained
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7):
on a one-point space with `η ≡ (1 − θ)/2` and `h ≡ 0`, the excess error is `θ`, the excess
exponential risk is `1 − √(1 − θ²)` and the excess logistic risk is `1 − H₂((1 + θ)/2)`. -/
theorem psi_transform_bounds_attained (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2) (fun _ => 0) -
        ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
          (BayesScore (fun _ : Unit => (1 - θ) / 2)) = θ ∧
    ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2) Real.exp (fun _ => 0) -
        ∫ x, 2 * Real.sqrt ((fun _ : Unit => (1 - θ) / 2) x * (1 - (fun _ : Unit => (1 - θ) / 2) x))
          ∂(Measure.dirac ()) = 1 - Real.sqrt (1 - θ ^ 2) ∧
    ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
        (fun t => Real.logb 2 (1 + Real.exp t)) (fun _ => 0) -
        ∫ x, (-((fun _ : Unit => (1 - θ) / 2) x * Real.logb 2 ((fun _ : Unit => (1 - θ) / 2) x)) -
          (1 - (fun _ : Unit => (1 - θ) / 2) x) * Real.logb 2 (1 - (fun _ : Unit => (1 - θ) / 2) x))
          ∂(Measure.dirac ()) =
      ((1 + θ) * Real.log (1 + θ) + (1 - θ) * Real.log (1 - θ)) / (2 * Real.log 2) := by sorry

end FoundationsML.ModelSelection
