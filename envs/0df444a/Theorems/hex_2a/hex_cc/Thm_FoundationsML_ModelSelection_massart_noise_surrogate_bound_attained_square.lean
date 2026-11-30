-- Prove2me | Theorems.hex_2a.hex_cc.Thm_FoundationsML_ModelSelection_massart_noise_surrogate_bound_attained_square
-- name    : FoundationsML.ModelSelection.massart_noise_surrogate_bound_attained_square
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:57:46.666347+00:00
-- url     : https://prove2.me/theorems/2acc5285-a581-5367-9a46-2649bcaf6222
-- title:
--   Massart-noise bound of Theorem 4.7 is attained by the square and squared hinge losses
-- statement:
--   The linear excess-error bound of Theorem 4.7 under Massart's noise condition cannot be improved for the square and squared hinge losses.
--
--   Recall `convex_surrogate_bound_massart_noise`. Suppose Zhang's condition holds with exponent $s$ and constant $c$, and Massart's condition $|\eta(x)-\frac12|\ge\frac\gamma2$ holds. Then
--   $$R(h)-R^*\le2c^s\Big(\frac\gamma2\Big)^{1-s}\big(\mathcal L_\Phi(h)-\mathcal L^*_\Phi\big).$$
--   For the square loss $\Phi(u)=(1+u)^2$ and the squared hinge loss $\Phi(u)=\max(0,1+u)^2$, Exercises 4.2 and 4.3 give $s=2$ and $c=\frac12$, with $\mathcal L^*_\Phi=\mathbb E[4\eta(1-\eta)]$.
--
--   Let $0<\gamma\le1$. Take $D_{\mathcal X}$ to be a point mass, $\eta\equiv\frac{1-\gamma}{2}$, and the scoring function $h\equiv0$. Then:
--
--   1. Massart's condition holds: $|\eta-\frac12|=\frac\gamma2$;
--   2. the excess error is $R(h)-R^*=\gamma$;
--   3. for both losses,
--   $$\gamma=2\Big(\frac12\Big)^2\Big(\frac\gamma2\Big)^{-1}\big(\mathcal L_\Phi(h)-\mathcal L^*_\Phi\big),$$
--   since $\mathcal L_\Phi(h)-\mathcal L^*_\Phi=1-(1-\gamma^2)=\gamma^2$.
--
--   So the constant $2c^s(\gamma/2)^{1-s}$ in the Massart bound is attained, for every margin $\gamma$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76), Exercises 4.2 and 4.3 (p. 78); sharpness of the Massart-noise refinement

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Sharpness of the Massart-noise form of Theorem 4.7 (`convex_surrogate_bound_massart_noise`;
Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7,
p. 76, Exercises 4.2–4.3): for the square and squared hinge losses (`s = 2`, `c = 1/2`), a point
mass with `η = (1 − γ)/2` and `h ≡ 0` satisfies Massart's condition with margin `γ/2` and attains
`R(h) − R* = 2 c^s (γ/2)^{1−s} (L_Φ(h) − L*_Φ) = γ`. -/
theorem massart_noise_surrogate_bound_attained_square (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ x : Unit, γ / 2 ≤ |BayesScore (fun _ : Unit => (1 - γ) / 2) x|) ∧
    ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - γ) / 2) (fun _ => 0) -
        ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - γ) / 2)
          (BayesScore (fun _ : Unit => (1 - γ) / 2)) = γ ∧
    γ = 2 * (1 / 2 : ℝ) ^ (2 : ℝ) * (γ / 2) ^ (1 - 2 : ℝ) *
      (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - γ) / 2)
        (fun t => (1 + t) ^ 2) (fun _ => 0) -
      ∫ x, 4 * (fun _ : Unit => (1 - γ) / 2) x * (1 - (fun _ : Unit => (1 - γ) / 2) x)
        ∂(Measure.dirac ())) ∧
    γ = 2 * (1 / 2 : ℝ) ^ (2 : ℝ) * (γ / 2) ^ (1 - 2 : ℝ) *
      (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - γ) / 2)
        (fun t => (max 0 (1 + t)) ^ 2) (fun _ => 0) -
      ∫ x, 4 * (fun _ : Unit => (1 - γ) / 2) x * (1 - (fun _ : Unit => (1 - γ) / 2) x)
        ∂(Measure.dirac ())) := by sorry

end FoundationsML.ModelSelection
