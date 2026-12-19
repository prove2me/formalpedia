-- Prove2me | Theorems.hex_48.hex_ac.Thm_ReputationExit_first_order_condition_normal_normal
-- name    : ReputationExit.first_order_condition_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:35:01.106089+00:00
-- url     : https://prove2.me/theorems/48ac8b9e-46ed-5ad2-abfc-40778e57f718
-- title:
--   Normal-normal game: every $c^*\in c^*(0)$ is interior and satisfies $\kappa'(c^*)=\frac{\varphi(\theta^*)(1-\kappa(c^*))}{(1+c^*)^2S(1-S)}$
-- statement:
--   This characterizes the regime's limiting commitment posture $c^*(0)$ by an explicit first-order condition in the normal-normal game of Luo, *Reputation in the Shadow of Exit* (footnote 21; Section 5.2, pp. 21–22).
--
--   **Setting.** Fix $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$ (the regularity condition of footnote 22). Assume also that $\kappa$ is differentiable on $(0,\bar c)$. The regime strength is $\theta\sim\mathcal N(\mu,v)$ with $\mu\in(0,1)$ and $v>0$, with density $\varphi_{\mu,v}$. Signals are $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$ and $w>0$.
--
--   **Statement.** The set $c^*(0)$ is nonempty. Every $c^*\in c^*(0)$ lies in $(0,\bar c)$ and satisfies
--
--   $$
--   \kappa'(c^*)=\frac{\varphi_{\mu,v}(\theta^*)\,\big(1-\kappa(c^*)\big)}{(1+c^*)^2\,S\,(1-S)},\qquad \theta^*=\frac1{1+c^*},\quad S=P(\theta\ge\theta^*).
--   $$
--
--   The marginal cost of a tougher posture equals its marginal survival benefit, which is valued at the limit commitment payoff. Together with uniqueness of the solution, this determines the commitment action of Theorem 2 from the primitives $(\mu,v,\kappa)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (c*(0)); footnotes 21-22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22 and footnote 22, normal-normal game of footnote 21: if κ'(0) = 0 and κ is differentiable on (0, c̄), then c*(0) is nonempty and every `c* ∈ c*(0)` lies in (0, c̄) and satisfies `κ'(c*) = φ(θ*)(1-κ(c*)) / ((1+c*)² S(1-S))`, with `θ* = 1/(1+c*)`, `φ` the N(μ, v) density and `S = P(θ ≥ θ*)`. -/
theorem first_order_condition_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (hdiff : ∀ c ∈ Set.Ioo 0 cmax, DifferentiableAt ℝ kappa c)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    G.cstarZero.Nonempty ∧
      ∀ c ∈ G.cstarZero, c ∈ Set.Ioo 0 cmax ∧
        deriv kappa c = gaussianPDFReal mu v (1 / (1 + c)) * (1 - kappa c) /
          ((1 + c) ^ 2 * ((∫ θ in Set.Ici (1 / (1 + c)), gaussianPDFReal mu v θ) *
            (1 - ∫ θ in Set.Ici (1 / (1 + c)), gaussianPDFReal mu v θ))) := by sorry

end ReputationExit
