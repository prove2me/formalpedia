-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n3_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:17:05.029512+00:00
-- url     : https://prove2.me/submissions/2c31dd51-b1a4-4407-b57a-cb3dd8038a8e

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    z ^ 6 + 2 * x ^ 3 * y ^ 3 - 3 * x ^ 2 * y ^ 2 * z ^ 2 = (z ^ 2 - x * y) ^ 2 * (z ^ 2 + 2 * x * y) ∧
    3 * x ^ 2 * y ^ 2 * z ^ 2 ≤ z ^ 6 + 2 * x ^ 3 * y ^ 3 ∧
    (z ^ 6 + 2 * x ^ 3 * y ^ 3 = 3 * x ^ 2 * y ^ 2 * z ^ 2 ↔ z ^ 2 = x * y) := by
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
  have i1 : (z ^ 6 + 2 * x ^ 3 * y ^ 3) - 3 * x ^ 2 * y ^ 2 * z ^ 2 = (z ^ 2 - x * y) ^ 2 * (z ^ 2 + 2 * x * y) := by grind
  have hp : 0 < z ^ 2 + 2 * x * y := by
    have e1 : z ^ 2 = z * z := by grind
    have := Int.mul_pos hz hz
    have := Int.mul_pos hx hy
    have e2 : 2 * x * y = 2 * (x * y) := by grind
    omega
  have hn := Int.mul_nonneg (sq (z ^ 2 - x * y)) (Int.le_of_lt hp)
  refine ⟨i1, by omega, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hz : (z ^ 2 - x * y) ^ 2 * (z ^ 2 + 2 * x * y) = 0 := by omega
    rcases Int.mul_eq_zero.mp hz with h' | h'
    · have := sqz _ h'
      omega
    · omega
  · have h0 : z ^ 2 - x * y = 0 := by omega
    have h00 : (z ^ 2 - x * y) ^ 2 = 0 := by rw [h0]; decide
    rw [h00, Int.zero_mul] at i1
    omega
