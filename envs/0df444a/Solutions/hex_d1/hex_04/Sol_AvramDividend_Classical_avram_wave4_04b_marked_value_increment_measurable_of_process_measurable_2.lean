-- Prove2me | solution 2 for AvramDividend.Classical.avram_wave4_04b_marked_value_increment_measurable_of_process_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:08.529493+00:00
-- url     : https://prove2.me/submissions/71b44a0a-f2d5-4df6-9583-079ab0bcc6a0

import Mathlib

open MeasureTheory Set
open scoped NNReal Classical
noncomputable section
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (m : MeasurableSpace (ℝ≥0 × Ω))
    (U : ℝ≥0 × Ω → ℝ)
    (hU : Measurable[m] U)
    (w : ℝ → ℝ) (hw : Measurable w) :
    Measurable[m.prod inferInstance]
      (fun z : (ℝ≥0 × Ω) × ℝ =>
        w (U z.1 + z.2) - w (U z.1)) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
