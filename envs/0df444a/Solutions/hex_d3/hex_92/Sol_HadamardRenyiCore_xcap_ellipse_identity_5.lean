-- Prove2me | solution 5 for HadamardRenyiCore.xcap_ellipse_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:02:35.489491+00:00
-- url     : https://prove2.me/submissions/a7f04ec4-6313-42ca-afb6-ccf0159917e9

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_1a.hex_75.Thm_HadamardRenyiCore_expand_sq_sub
import Theorems.hex_0f.hex_fb.Thm_HadamardRenyiCore_sq_mul_sq

open HadamardRenyiCore

theorem solution (s x y : Int) :
    2 * ((s * s) * (x * x)) + (s * s) * (y * y) - 4 * (s * x * y) =
      2 * ((s * x - y) * (s * x - y)) + (s * s - 2) * (y * y) := by
  rw [expand_sq_sub (s * x) y, ← sq_mul_sq s x]
  rw [Int.mul_add, Int.mul_sub, Int.sub_mul]
  have a1 : 2 * (2 * ((s * x) * y)) = 4 * (s * x * y) := by
    rw [← Int.mul_assoc 2 2 (s * x * y)]; rfl
  rw [a1]
  omega
