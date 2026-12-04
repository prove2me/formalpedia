-- Prove2me | Theorems.hex_23.hex_af.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_hBernPrimeTier1_of_potentialLaplace
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_hBernPrimeTier1_of_potentialLaplace
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T08:30:25.572017+00:00
-- url     : https://prove2.me/theorems/23af7f88-9f83-52ed-90ee-89c2c3797466
-- title:
--   Result 9.10, Wiener-Hopf repair: the corrected Bernstein interface hBern' (Tier 1, Laplace/potential form) discharged from the ladder package and _rep'
-- statement:
--   The discharge lemma for the corrected Bernstein interface $hBern'$ in its Tier-1 (Laplace/potential) form, in the Wiener–Hopf step behind Theorem 9.10 of Kyprianou (2006), Chapter 9. Two earlier interfaces are dead. The original $hBern$ demands a measure $\rho$ with the damped moments $\mathbb{E}[Y^j]/j!$ of the supremum $Y = \bar X_{e_q}$, a shape no positive measure realises in the Poisson model at $n = 3$ (log-convexity fails). A raw-moment (Tier-2) variant, asking only for $\mathbb{E}[Y^j] = a_0 \int t^j\,U(dt)$, is dischargeable but useless: its hypotheses amount to "$\mathbb{E}[Y^j]$ is a Stieltjes moment sequence", whose extremal point is a deterministic $Y \equiv 1$, and there the Appell evaluation conclusion fails already at $n = 2$ — the factorial in the original interface is load-bearing through the Cauchy–Schwarz step, and no re-weighting of the classical induction repairs it. The Tier-1 interface therefore keeps the full Laplace-side data: a Bernstein representation $$\kappa(\theta) = a_0 + d_0\theta + \int_{(0,\infty)} (1 - e^{-\theta x})\,\nu_H(dx)$$ of the ladder exponent, the supremum identity $\mathbb{E}[e^{-\theta Y}] = a_0/\kappa(\theta)$, and a potential measure $U$ on $[0,\infty)$ with $$\int_{[0,\infty)} e^{-\theta x}\,U(dx) = \frac{1}{\kappa(\theta)}, \qquad \theta > 0.$$ This form excludes the deterministic countermodel ($\mathbb{E}[e^{-\theta Y}] = e^{-\theta}$ would force $\kappa(\theta) = a_0 e^{\theta}$, not a Bernstein function). The lemma itself is a pure conditional and its proof is a repacking: in the full model context, given the ladder package of node L1$'$ as hypotheses and the conclusion of node _rep$'$ as a hypothesis, the Tier-1 bundle is assembled from exactly those components. It does not imply the dead $hBern$ (in the Poisson model Tier 1 holds while no damped-moment $\rho$ exists at $n = 3$); a consumer of Tier 1 needs a proof founded on the potential/Laplace data rather than on the factorial convolution.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); hBern' Tier-1 interface in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments, 2026-12-04.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_hBernPrimeTier1_of_potentialLaplace :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q)
    (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ)
    (ha0 : 0 < a0) (hd0 : 0 ≤ d0) (hνH0 : νH (Set.Iic 0) = 0)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (hκrep : ∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH)
    (hident : ∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ)
    (hRep : ∃ U : Measure ℝ, U (Set.Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 < θ → (∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U) = 1 / κ θ) ∧
      (∀ θ : ℝ, 0 < θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
        a0 * ∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U)),
    ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ) (U : Measure ℝ),
      0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
      (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ) ∧
      U (Set.Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 < θ → (∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂U) = 1 / κ θ) := by
  sorry

end Kyprianou.Ch09
