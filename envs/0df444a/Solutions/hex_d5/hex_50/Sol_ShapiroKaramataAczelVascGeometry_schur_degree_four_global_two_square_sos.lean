-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.schur_degree_four_global_two_square_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:17:11.556162+00:00
-- url     : https://prove2.me/submissions/678bb7c0-1ca5-4b23-af37-308dfbc0a3d5

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (x y z : Int) :
    4 * (x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y))
      = (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z) ^ 2
        + 3 * (y - z) ^ 2 * (x - y - z) ^ 2 ∧
    0 ≤ x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y) := by
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := by
    intro t
    have e : t ^ 2 = t * t := by grind
    rw [e]
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have sqz : ∀ t : Int, t ^ 2 = 0 → t = 0 := by
    intro t h
    have e : t * t = 0 := by grind
    rcases Int.mul_eq_zero.mp e with h | h <;> exact h
  have pz : ∀ p t : Int, 0 < p → p * t ^ 2 = 0 → t = 0 := by
    intro p t hp h
    rcases Int.mul_eq_zero.mp h with h | h
    · omega
    · exact sqz t h
  have i1 : 4 * (x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y))
      = (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z) ^ 2
        + 3 * (y - z) ^ 2 * (x - y - z) ^ 2 := by grind
  have i2 : 4 * (x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y))
      = (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z) ^ 2
        + 3 * ((y - z) ^ 2 * (x - y - z) ^ 2) := by grind
  have := sq (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z)
  have := Int.mul_nonneg (sq (y - z)) (sq (x - y - z))
  exact ⟨i1, by omega⟩
