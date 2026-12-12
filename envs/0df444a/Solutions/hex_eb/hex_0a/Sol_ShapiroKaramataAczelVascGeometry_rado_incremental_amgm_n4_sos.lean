-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n4_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:17:26.882304+00:00
-- url     : https://prove2.me/submissions/0db08040-ba1b-483b-8261-804bfcf3a90d

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (W T : Int) (hW : 0 < W) (hT : 0 < T) :
    W ^ 4 + 3 * T ^ 4 - 4 * T ^ 3 * W = (W - T) ^ 2 * (W ^ 2 + 2 * W * T + 3 * T ^ 2) ∧
    4 * T ^ 3 * W ≤ W ^ 4 + 3 * T ^ 4 ∧
    (W ^ 4 + 3 * T ^ 4 = 4 * T ^ 3 * W ↔ W = T) := by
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
  have i1 : (W ^ 4 + 3 * T ^ 4) - 4 * T ^ 3 * W = (W - T) ^ 2 * (W ^ 2 + 2 * W * T + 3 * T ^ 2) := by grind
  have hp : 0 < W ^ 2 + 2 * W * T + 3 * T ^ 2 := by
    have e1 : W ^ 2 = W * W := by grind
    have e2 : T ^ 2 = T * T := by grind
    have := Int.mul_pos hW hW
    have := Int.mul_pos hW hT
    have e3 : 2 * W * T = 2 * (W * T) := by grind
    have := Int.mul_pos hT hT
    omega
  have hn := Int.mul_nonneg (sq (W - T)) (Int.le_of_lt hp)
  refine ⟨i1, by omega, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hz : (W - T) ^ 2 * (W ^ 2 + 2 * W * T + 3 * T ^ 2) = 0 := by omega
    rcases Int.mul_eq_zero.mp hz with h' | h'
    · have := sqz _ h'
      omega
    · omega
  · have h0 : W - T = 0 := by omega
    have h00 : (W - T) ^ 2 = 0 := by rw [h0]; decide
    rw [h00, Int.zero_mul] at i1
    omega
