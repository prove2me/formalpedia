-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_evalZero
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T00:33:00.88478+00:00
-- url     : https://prove2.me/submissions/d163c026-cd28-4b4a-83e9-c058ec112004
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_53.hex_f2.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments
import Theorems.hex_f0.hex_a9.Thm_Kyprianou_Ch09_stageC_result_9_10_appellEvalZeroOfBernstein
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      (Q n).eval 0 ≤ 0 := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρ4⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  exact Kyprianou.Ch09.stageC_result_9_10_appellEvalZeroOfBernstein
    (P.prod ν) (Kyprianou.Ch09.B1.expMaximum X e) n Q hn hQ
    ⟨ρ, hρ1, hρ2, hρ3, hρ4⟩
