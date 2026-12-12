-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.mordell_shapiro_n4_cauchy_schwarz_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:15:31.537917+00:00
-- url     : https://prove2.me/submissions/c4082f30-4a15-4b21-bbbc-9a4ac1c1c6b7

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (a b c d : Int) :
    (a + b + c + d) ^ 2 - 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      = (a - c) ^ 2 + (b - d) ^ 2 ∧
    2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b)) ≤ (a + b + c + d) ^ 2 ∧
    ((a + b + c + d) ^ 2 = 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      ↔ a = c ∧ b = d) := by
  have hid : (a + b + c + d) ^ 2 - 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      = (a - c) ^ 2 + (b - d) ^ 2 := by grind
  have h1 := sq_nonneg_int (a - c)
  have h2 := sq_nonneg_int (b - d)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have e1 := sq_eq_zero_int (by omega : (a - c) ^ 2 = 0)
    have e2 := sq_eq_zero_int (by omega : (b - d) ^ 2 = 0)
    omega
  · rintro ⟨rfl, rfl⟩; grind
