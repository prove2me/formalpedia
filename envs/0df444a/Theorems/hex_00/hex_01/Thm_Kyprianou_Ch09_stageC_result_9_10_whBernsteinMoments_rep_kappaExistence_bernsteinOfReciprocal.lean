-- Prove2me | Theorems.hex_00.hex_01.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal
-- status  : Open
-- author  : @pageman
-- created : 2026-12-04T07:21:21.339794+00:00
-- url     : https://prove2.me/theorems/00017fd8-ca6e-5477-9641-97d50ba2350d
-- title:
--   Result 9.10, ladder repair K1: the reciprocal supremum Laplace transform is a Bernstein function
-- statement:
--   Node K1 of the ladder repair behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the Wiener–Hopf crux, isolated. In the full model context, the reciprocal of the supremum's Laplace transform, $\theta \mapsto 1/\mathbb{E}[e^{-\theta Y}]$ for $Y = \bar X_{e_q}$, is a Bernstein function: there are $d_0 \ge 0$ and a measure $\nu_H$ on $(0,\infty)$ with $\int (1 \wedge x)\,\nu_H(dx) < \infty$ such that $$\frac{1}{\mathbb{E}[e^{-\theta Y}]} = 1 + d_0 \theta + \int_{(0,\infty)} (1 - e^{-\theta x})\,\nu_H(dx), \qquad \theta \ge 0.$$ This is the ladder form of the Wiener–Hopf factorisation (Kyprianou, Theorem 7.11) read as a statement about $\varphi^+$ alone: $1/\mathbb{E}[e^{-\theta Y}] = \kappa(q,\theta)/\kappa(q,0)$, the ladder exponent normalised by its killing rate, and the representing data above is the ladder data of node L1' divided by $\kappa(q,0)$. Only the ascending factor appears — there is no descending factor and no product identity, which is what keeps the statement true for heavy negative jump tails and for lattice-valued suprema (Poisson case: $1/\mathbb{E}[e^{-\theta Y}] = 1 + (1 - e^{-\theta})/q$). Classically the proof is the ladder-height construction; the Chapter 9 corpus and Mathlib contain no local-time or ladder object, so this node is the honest hard core of the repair and is expected to stand open until a ladder construction or a context bridge from the Chapter 6 Wiener–Hopf corpus is built.
-- source:
--   Kyprianou (2006), Chapter 7 (Theorem 7.11) and Chapter 9, Theorem 9.10 context; node K1 of the ladder repair in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal :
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
    ∃ (d0 : ℝ) (νH : Measure ℝ),
      0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → 1 / (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
        1 + d0 * θ + ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) := by
  sorry

end Kyprianou.Ch09
