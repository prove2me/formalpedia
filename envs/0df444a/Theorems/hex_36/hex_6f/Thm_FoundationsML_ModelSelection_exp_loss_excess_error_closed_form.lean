-- Prove2me | Theorems.hex_36.hex_6f.Thm_FoundationsML_ModelSelection_exp_loss_excess_error_closed_form
-- name    : FoundationsML.ModelSelection.exp_loss_excess_error_closed_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:56.219003+00:00
-- url     : https://prove2.me/theorems/366ff5bb-599a-5d84-832c-bfe300b09094
-- title:
--   Exponential loss: $R(h)-R^*\le\sqrt2\,(\mathcal L_{\exp}(h)-\mathbb E[2\sqrt{\eta(1-\eta)}])^{1/2}$
-- statement:
--   Excess-error bound for the exponential loss, with the optimal exponential loss in closed form (Section 4.7).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and let $\eta:\mathcal X\to(0,1)$ be measurable, with $\eta(x)=\mathbb P[y=+1\mid x]$. For the exponential loss $\Phi(u)=e^u$, the expected $\Phi$-loss of a scoring function $h$ is
--   $$\mathcal L_{\exp}(h)=\mathbb E_{x\sim D_{\mathcal X}}\big[\eta(x)e^{-h(x)}+(1-\eta(x))e^{h(x)}\big].$$
--   Then for every measurable $h:\mathcal X\to\mathbb R$ with $\mathcal L_{\exp}(h)<\infty$ (integrable loss),
--   $$R(h)-R^*\ \le\ \sqrt2\,\Big(\mathcal L_{\exp}(h)-\mathbb E_{x\sim D_{\mathcal X}}\Big[2\sqrt{\eta(x)(1-\eta(x))}\Big]\Big)^{1/2}.$$
--
--   The book states that the exponential loss satisfies the assumption of Theorem 4.7 with $s=2$ and $c=\frac1{\sqrt2}$, giving $R(h)-R^*\le\sqrt2\,(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)^{1/2}$. Here the optimal $\Phi$-loss is computed explicitly: the $\Phi$-Bayes solution is $h^*_\Phi(x)=\frac12\log\frac{\eta(x)}{1-\eta(x)}$, which is measurable, and $\mathcal L^*_\Phi=\mathbb E[2\sqrt{\eta(1-\eta)}]$ (see `exp_phi_loss_pointwise_min`). The bound therefore no longer refers to $h^*_\Phi$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 and the exponential-loss example (p. 77)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 for the exponential loss with the optimal Φ-loss in closed form (Mohri,
Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 77):
for measurable `η` with values in `(0,1)` and any measurable `h` with integrable exponential loss,
`R(h) − R* ≤ √2 (L_exp(h) − E[2 √(η(1 − η))])^{1/2}`, since `L*_exp = E[2 √(η(1 − η))]`. -/
theorem exp_loss_excess_error_closed_form {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Ioo (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      Real.sqrt 2 * (ExpectedPhiLoss DX η Real.exp h -
        ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX) ^ (1 / 2 : ℝ) := by sorry

end FoundationsML.ModelSelection
