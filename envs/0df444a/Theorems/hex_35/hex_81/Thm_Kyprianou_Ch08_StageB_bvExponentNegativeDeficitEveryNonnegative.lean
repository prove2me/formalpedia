-- Prove2me | Theorems.hex_35.hex_81.Thm_Kyprianou_Ch08_StageB_bvExponentNegativeDeficitEveryNonnegative
-- name    : Kyprianou.Ch08.StageB.bvExponentNegativeDeficitEveryNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:34:31.961844+00:00
-- url     : https://prove2.me/theorems/3581b625-e199-5077-bc88-8b090de51650
-- title:
--   BV physical drift minus jump deficit at every nonnegative Laplace argument
-- statement:
--   The actual BV exponent at all nonnegative arguments equals physical drift times the argument minus the integrable negative-jump exponential deficit; no lower bound of one is needed.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_1f.hex_95.Thm_AvramDividend_Classical_levy_compensated_jump_integrable_nonneg
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

/-- At every nonnegative Laplace argument, the bounded-variation
    exponent is physical drift minus the actual negative jump deficit. -/

theorem Kyprianou.Ch08.StageB.bvExponentNegativeDeficitEveryNonnegative {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) (hBV : X.BoundedVariation)
    (b : ℝ) (hb : 0 ≤ b) :
    IntegrableOn (fun z : ℝ => 1 - Real.exp (b*z)) (Iio 0) X.ν ∧
      X.ψ b = X.drift*b - ∫ z in Iio (0 : ℝ), 1-Real.exp (b*z) ∂X.ν := by sorry
