-- Prove2me | Theorems.hex_1b.hex_b9.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_ladderHeightSubordinator
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_ladderHeightSubordinator
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T12:45:30.078206+00:00
-- url     : https://prove2.me/theorems/1bb9326b-0aef-5f76-a14e-a9065573059a
-- title:
--   Result 9.10, ladder build L1: the ladder-height subordinator and its exponent
-- statement:
--   Node L1 of the ladder build (route R2) behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the interface of the bivariate ladder process, in the form the rest of the build consumes. No ladder object exists in the Chapter 9 definitions, so the ladder data is asserted existentially. In the full model context there are a process $H$, a two-variable function $\kappa$, and Bernstein data $a_0 \ge 0$, $d_0 \ge 0$, $\nu_H$ on $(0,\infty)$ with $\int (1 \wedge x)\,\nu_H(dx) < \infty$, such that: $H$ is a Lévy process in the platform's sense (`LevyFoundations.IsLevyProcess`), each $H_t$ is a.e. measurable, $H$ is a.e. nondecreasing, every ladder height is an attained supremum of $X$ ($H_t(\omega) = \bar X_s(\omega)$ for some $s$, a.e.), $H$ has the Laplace identity $\mathbb{E}[e^{-\theta H_t}] = e^{-t\kappa(0,\theta)}$, $\kappa(q,\theta) > 0$ for all $\theta \ge 0$, and at the fixed horizon rate $q$ the exponent has the Bernstein representation $$\kappa(q,\theta) = a_0 + d_0 \theta + \int_{(0,\infty)} (1 - e^{-\theta x})\,\nu_H(dx), \qquad \theta \ge 0.$$ This is the ascending ladder-height subordinator of fluctuation theory (Bertoin, Chapter VII; Kyprianou, Chapter 7) with its Laplace exponent, normalised so that no local-time or inverse-local-time object is needed: only the height marginal and the exponent at rate $q$ are recorded. The package is satisfiable also in the degenerate case of a nonincreasing process, where $H \equiv 0$ and $\kappa(q,\cdot)$ is a positive constant. This is the hardest node of the ladder build: it is the ladder construction itself.
-- source:
--   Kyprianou (2006), Chapter 7 (ladder processes) and Chapter 9, Theorem 9.10 context; node L1 of the R2 ladder build in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_ladderHeightSubordinator :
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
      (B1.expMaximum X e) n Q),
    ∃ (H : ℝ≥0 → Ω → ℝ) (κ : ℝ → ℝ → ℝ) (a0 d0 : ℝ) (νH : Measure ℝ),
      LevyFoundations.IsLevyProcess H P ∧
      (∀ t : ℝ≥0, AEMeasurable (H t) P) ∧
      (∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => H t ω)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∃ s : ℝ≥0, H t ω = B1.pathSupAt X ((s : WithTop ℝ≥0)) ω) ∧
      (∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
        (∫ ω, Real.exp (-θ * H t ω) ∂P) = Real.exp (-(t : ℝ) * κ 0 θ)) ∧
      (∀ θ : ℝ, 0 ≤ θ → 0 < κ q θ) ∧
      0 ≤ a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ q θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) := by
  sorry

end Kyprianou.Ch09
