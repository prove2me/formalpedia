-- Prove2me | Theorems.hex_1d.hex_7c.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_massart_noise
-- name    : FoundationsML.ModelSelection.convex_surrogate_bound_massart_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:14:25.395137+00:00
-- url     : https://prove2.me/theorems/1d7c4725-72d3-5c93-afd4-61093f163b0a
-- title:
--   Theorem 4.7 under Massart noise $|\eta-\frac12|\ge\frac\gamma2$: $R(h)-R^*\le2c^s(\gamma/2)^{1-s}(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)$
-- statement:
--   Under Massart's low-noise condition, Theorem 4.7 improves from a $1/s$-power to a linear comparison between excess error and excess surrogate risk.
--
--   Assume the setting of Theorem 4.7:
--
--   - $D_{\mathcal X}$ is a probability distribution and $\eta:\mathcal X\to[0,1]$ is measurable;
--   - $\Phi$ is convex and non-decreasing, and $h^*_\Phi$ is a pointwise minimizer of $L_\Phi(x,\cdot)$ with integrable loss;
--   - for some $s\ge1$ and $c>0$, every $x$ satisfies $|h^*(x)|^s\le c^s(\Phi(0)-L_\Phi(x,h^*_\Phi(x)))$, where $h^*=\eta-\frac12$.
--
--   Assume in addition **Massart's noise condition**: for some $\gamma>0$,
--   $$\Big|\eta(x)-\tfrac12\Big|\ge\frac{\gamma}{2}\qquad\text{for all }x .$$
--   Then for every measurable $h$ with integrable $\Phi$-loss,
--   $$R(h)-R^*\le2\,c^s\Big(\frac{\gamma}{2}\Big)^{1-s}\big(\mathcal L_\Phi(h)-\mathcal L_\Phi(h^*_\Phi)\big).$$
--
--   For $s=1$ (hinge loss) this is Theorem 4.7 itself. For $s=2$, the case of the exponential, logistic, square and squared hinge losses, it replaces the rate $(\mathcal L_\Phi(h)-\mathcal L_\Phi^*)^{1/2}$ by the faster linear rate $\frac{4c^2}{\gamma}(\mathcal L_\Phi(h)-\mathcal L_\Phi^*)$. A small excess surrogate risk thus forces a proportionally small excess classification error when the labels are not too noisy.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76); low-noise refinement as in Bartlett, Jordan, McAuliffe, JASA 2006, Section 2.3 (Massart noise)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 under Massart's noise condition (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Theorem 4.7, p. 76): if moreover `|η(x) − 1/2| ≥ γ/2` for all `x`,
the excess error is bounded LINEARLY in the excess Φ-risk:
`R(h) − R* ≤ 2 c^s (γ/2)^{1−s} (L_Φ(h) − L*_Φ)`, instead of `2c (L_Φ(h) − L*_Φ)^{1/s}`. -/
theorem convex_surrogate_bound_massart_noise {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (s c : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hbound : ∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x)))
    (γ : ℝ) (hγ : 0 < γ) (hmassart : ∀ x, γ / 2 ≤ |BayesScore η x|)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      2 * c ^ s * (γ / 2) ^ (1 - s) *
        (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) := by sorry

end FoundationsML.ModelSelection
