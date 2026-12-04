-- Prove2me | Theorems.hex_24.hex_17.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_cmDensity_laplaceFromSurvival
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_cmDensity_laplaceFromSurvival
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T12:57:24.287066+00:00
-- url     : https://prove2.me/theorems/241779fa-245f-578d-bef5-26380b97b4fe
-- title:
--   Result 9.10, Wiener-Hopf build N3-T: the Laplace identity from the survival representation
-- statement:
--   Node T of the decomposition of N3 (cmDensity): the transfer step. In the full Chapter 9 model context, given the factorisation package and the survival-function mixture representation of node S (an atom $a$ and a measure $\rho_0$ on $(0,\infty)$ with $a + \rho_0((0,\infty)) = 1$ and $P(Y > y) = \int e^{-y/t}\,\rho_0(dt)$), the remaining conclusion of N3 follows: the same pair $(a, \rho_0)$ satisfies $$E[e^{-\theta Y}] = a + \int_{(0,\infty)} (1 + \theta t)^{-1} \, \rho_0(dt), \qquad \theta \ge 0,$$ where $Y = \bar X_{e_q}$. The proof is pure measure theory: the layer-cake identity $E[e^{-\theta Y}] = 1 - \theta \int_0^\infty e^{-\theta y} P(Y > y)\,dy$, the survival representation substituted pointwise, Tonelli's theorem, and the elementary integral $\int_0^\infty e^{-\theta y} e^{-y/t}\,dy = t/(1+\theta t)$. No Wiener\u2013Hopf content remains in this node.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; WORMHOLE/MDL v1.1 R3/N3 decomposition of stageC_result_9_10_whBernsteinMoments_rep_cmDensity and of the repaired Bernstein node N2', 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_cmDensity_laplaceFromSurvival :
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
    (hFact : ∃ b variance : ℝ, (0 ≤ variance ∧
      ∀ θ : ℝ,
        Integrable (fun y : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1 - Complex.I * (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) jumpMeasure ∧
        ∀ t : ℝ≥0,
          (∫ ω, Complex.exp (Complex.I * (θ : ℂ) * (X t ω : ℂ)) ∂P) =
          Complex.exp ((t : ℝ) * (Complex.I * (b : ℂ) * (θ : ℂ) -
            (variance : ℂ) * (θ : ℂ) ^ 2 / 2 +
            ∫ y, (fun y : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1 - Complex.I * (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) y ∂jumpMeasure))) ∧
      ∃ φp φm : ℝ → ℂ, (∀ θ : ℝ, 0 ≤ θ →
        (∫ pair, Complex.exp (-(θ : ℂ) * (B1.expMaximum X e pair : ℂ)) ∂(P.prod ν)) = φp θ ∧
        (∫ pair, Complex.exp (-(θ : ℂ) * ((X (WithTop.untopD 0 (e pair.2)) pair.1 - B1.expMaximum X e pair : ℝ) : ℂ)) ∂(P.prod ν)) = φm θ ∧
        φp θ * φm θ = (q : ℂ) / ((q : ℂ) - (-(b : ℂ) * (θ : ℂ) + (variance : ℂ) * (θ : ℂ) ^ 2 / 2 +
          ∫ y, (Complex.exp (-(θ : ℂ) * (y : ℂ)) - 1 + (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) ∂jumpMeasure))))
    (hSurv : ∃ a : ℝ, ∃ rho0 : Measure ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      rho0 (Set.Ici 0) ≤ 1 ∧ rho0 (Set.Iic 0) = 0 ∧
      a + (rho0 (Set.Ioi 0)).toReal = 1 ∧
      (∀ y : ℝ, 0 < y → ((P.prod ν) {pair : Ω × E | y < B1.expMaximum X e pair}).toReal =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y / t) ∂rho0)),
    ∃ a : ℝ, ∃ rho0 : Measure ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      rho0 (Set.Ici 0) ≤ 1 ∧ rho0 (Set.Iic 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
        a + ∫ t in Set.Ioi (0 : ℝ), (1 + θ * t)⁻¹ ∂rho0) ∧
      (∀ y : ℝ, 0 < y → ((P.prod ν) {pair : Ω × E | y < B1.expMaximum X e pair}).toReal =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y / t) ∂rho0) := by
  sorry

end Kyprianou.Ch09
