-- Prove2me | Theorems.hex_2f.hex_0b.Thm_FoundationsML_ModelSelection_exp_loss_excess_risk_square_identity
-- name    : FoundationsML.ModelSelection.exp_loss_excess_risk_square_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:43:44.850879+00:00
-- url     : https://prove2.me/theorems/2f0bd98e-8061-5e74-afc2-88c8311a1c2f
-- title:
--   Exponential loss: $\mathcal L_\Phi(h)-\mathcal L^*_\Phi=\mathbb E[(\sqrt\eta e^{-h/2}-\sqrt{1-\eta}e^{h/2})^2]$
-- statement:
--   An exact formula for the excess exponential risk, for the exponential loss $\Phi(u)=e^u$ of Theorem 4.7 ($s=2$, $c=1/\sqrt2$).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Let $h$ be a measurable scoring function whose exponential loss
--   $$L_\Phi(x,h(x))=\eta(x)e^{-h(x)}+(1-\eta(x))e^{h(x)}$$
--   is integrable. Then
--   $$\mathcal L_\Phi(h)-\mathbb E_x\Big[2\sqrt{\eta(x)(1-\eta(x))}\Big]=\mathbb E_x\Big[\Big(\sqrt{\eta(x)}\,e^{-h(x)/2}-\sqrt{1-\eta(x)}\,e^{h(x)/2}\Big)^2\Big].$$
--
--   The subtracted term is the optimal exponential risk $\mathcal L^*_\Phi$, attained at $h^*_\Phi=\frac12\log\frac{\eta}{1-\eta}$. The identity writes the excess exponential risk as a mean square that vanishes exactly at $h^*_\Phi$. It is the exponential-loss analogue of the hinge identity `hinge_clipping_and_excess_risk_identity`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and exponential loss with s = 2, c = 1/sqrt 2 (p. 77)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Exponential loss in Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.7, pp. 76–77): the excess exponential risk is exactly
`E[(√η e^{−h/2} − √(1−η) e^{h/2})²]`, where `L*_exp = E[2√(η(1−η))]`. -/
theorem exp_loss_excess_risk_square_identity {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX) :
    ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX =
      ∫ x, (Real.sqrt (η x) * Real.exp (-h x / 2) -
        Real.sqrt (1 - η x) * Real.exp (h x / 2)) ^ 2 ∂DX := by sorry

end FoundationsML.ModelSelection
