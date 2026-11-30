-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.positive_sublinear_scale_inverse_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:06:16.019776+00:00
-- url     : https://prove2.me/submissions/3989fe39-4196-46e1-ba0d-700fccfc7cf1

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SublinearScaleInverse

/-- The inverse raw-size bound implicit in AppendixA's sublinear size equation. -/
theorem bound (ε : ℝ) (hε : 0 < ε) (m n : ℝ) (hm : 0 < m)
    (hscale : m ≤ n * m ^ (1 - ε)) : m ≤ n ^ (1 / ε) := by
  have hpow : m ^ ε ≤ n := by
    refine _root_.le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hm (1 - ε))
    calc
      m ^ ε * m ^ (1 - ε) = m := by rw [←Real.rpow_add hm];simp
      _ ≤ n * m ^ (1 - ε) := hscale
  have he : ε * (1 / ε) = 1 := by field_simp [ne_of_gt hε]
  calc
    m = (m ^ ε) ^ (1 / ε) := by rw [←Real.rpow_mul hm.le,he,Real.rpow_one]
    _ ≤ n ^ (1 / ε) := Real.rpow_le_rpow (Real.rpow_nonneg hm.le ε) hpow (by positivity)
end StudentTeacher976.Adaptivity.SublinearScaleInverse
end

section
open StudentTeacher976.Adaptivity
theorem solution (ε : ℝ) (hε : 0 < ε) (m n : ℝ) (hm : 0 < m)
    (hscale : m ≤ n * m ^ (1 - ε)) : m ≤ n ^ (1 / ε) := SublinearScaleInverse.bound ε hε m n hm hscale
end
