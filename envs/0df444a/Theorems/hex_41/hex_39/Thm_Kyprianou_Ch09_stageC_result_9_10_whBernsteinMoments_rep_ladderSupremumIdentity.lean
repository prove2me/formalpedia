-- Prove2me | Theorems.hex_41.hex_39.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_ladderSupremumIdentity
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_ladderSupremumIdentity
-- status  : Disproved
-- author  : @pageman
-- created : 2026-12-03T12:45:34.252254+00:00
-- url     : https://prove2.me/theorems/41395702-983e-535d-88ac-7f351e6153f5
-- title:
--   Result 9.10, ladder build L2: the supremum Laplace identity from the ladder exponent
-- statement:
--   Node L2 of the ladder build (route R2) behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the Wiener–Hopf supremum identity read off the ladder exponent. Given the ladder package of node L1 as a hypothesis (the height subordinator $H$, the exponent $\kappa$, and its Bernstein data at rate $q$), the Laplace transform of the exponential-horizon maximum $Y = \bar X_{e_q}$ is $$\mathbb{E}\left[e^{-\theta Y}\right] = \frac{\kappa(q,0)}{\kappa(q,\theta)}, \qquad \theta \ge 0.$$ This is Kyprianou's ladder form of the Wiener–Hopf factorisation (Theorem 7.11 in the source's numbering): the ascending factor $\varphi^+$ is the ratio of ladder exponents. Only the supremum factor appears — there is no descending factor $\varphi^-$ and no product identity $\varphi^+ \varphi^- = q/(q - \psi_L)$, which is exactly what makes this route available where node N1's factorisation statement is not (the residual factor and the Laplace exponent $\psi_L$ are Bochner integrals that degenerate for heavy negative jump tails, while the ladder exponent ratio does not). The mechanism is the memorylessness of the exponential clock applied at ladder epochs: $Y$ is the ladder height at an independent exponential time in ladder time.
-- source:
--   Kyprianou (2006), Chapter 7 (Wiener–Hopf via ladder exponents) and Chapter 9, Theorem 9.10 context; node L2 of the R2 ladder build in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_ladderSupremumIdentity :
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
    (H : ℝ≥0 → Ω → ℝ) (κ : ℝ → ℝ → ℝ) (a0 d0 : ℝ) (νH : Measure ℝ)
    (hLad : LevyFoundations.IsLevyProcess H P ∧
      (∀ t : ℝ≥0, AEMeasurable (H t) P) ∧
      (∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => H t ω)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∃ s : ℝ≥0, H t ω = B1.pathSupAt X ((s : WithTop ℝ≥0)) ω) ∧
      (∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
        (∫ ω, Real.exp (-θ * H t ω) ∂P) = Real.exp (-(t : ℝ) * κ 0 θ)) ∧
      (∀ θ : ℝ, 0 ≤ θ → 0 < κ q θ) ∧
      0 ≤ a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ q θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH)),
    ∀ θ : ℝ, 0 ≤ θ →
      (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) = κ q 0 / κ q θ := by
  sorry

end Kyprianou.Ch09
