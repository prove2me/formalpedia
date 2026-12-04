-- Prove2me | Theorems.hex_40.hex_42.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_cmDensity_survivalRepresentation
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_cmDensity_survivalRepresentation
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T12:43:59.889703+00:00
-- url     : https://prove2.me/theorems/4042f1fe-0540-533d-858b-7e08292270b6
-- title:
--   Result 9.10, Wiener-Hopf build N3-S: the survival-function mixture representation
-- statement:
--   Node S of the decomposition of N3 (cmDensity). In the full Chapter 9 model context, given the Wiener–Hopf factorisation package (the conclusion of node N1, taken as a hypothesis), the survival function of the exponential-horizon maximum $Y = \bar X_{e_q}$ is a mixture of exponentials: there exist $a \in [0,1]$ and a positive measure $\rho_0$ on $[0,\infty)$ of mass at most $1$, vanishing on $(-\infty,0]$, with $a + \rho_0((0,\infty)) = 1$ and $$P(Y > y) = \int_{(0,\infty)} e^{-y/t} \, \rho_0(dt), \qquad y > 0.$$ This is the Wiener–Hopf heart of N3: complete monotonicity of the survival function comes from the ladder/potential structure behind the factorisation, not from the factorisation identity alone; Bernstein's theorem (node N2') then supplies $\rho_0$. The companion node T derives the remaining Laplace-transform identity of N3 from this representation by layer cake and Tonelli, so S together with T closes N3.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; WORMHOLE/MDL v1.1 R3/N3 decomposition of stageC_result_9_10_whBernsteinMoments_rep_cmDensity and of the repaired Bernstein node N2', 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_cmDensity_survivalRepresentation :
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
          ∫ y, (Complex.exp (-(θ : ℂ) * (y : ℂ)) - 1 + (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) ∂jumpMeasure)))),
    ∃ a : ℝ, ∃ rho0 : Measure ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      rho0 (Set.Ici 0) ≤ 1 ∧ rho0 (Set.Iic 0) = 0 ∧
      a + (rho0 (Set.Ioi 0)).toReal = 1 ∧
      (∀ y : ℝ, 0 < y → ((P.prod ν) {pair : Ω × E | y < B1.expMaximum X e pair}).toReal =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y / t) ∂rho0) := by
  sorry

end Kyprianou.Ch09
