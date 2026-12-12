-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.popoviciu_lorentzian_holder_cubic_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:15:48.418483+00:00
-- url     : https://prove2.me/submissions/0a131020-7962-48f6-8b07-9b1e04d9b221

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (a₀ a₁ y₀ y₁ : Int)
    (ha1 : 0 ≤ a₁) (ha : a₁ ≤ a₀) (hy1 : 0 ≤ y₁) (hy : y₁ ≤ y₀) :
    (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 - (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2
      = (a₀ * y₁ - a₁ * y₀) ^ 2 *
          (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) ∧
    (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2 ≤ (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 ∧
    (0 < a₁ → 0 < y₁ → y₁ < y₀ →
      ((a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 = (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2 ↔ a₀ * y₁ = a₁ * y₀)) := by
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
  have d3 : y₀ ^ 3 - y₁ ^ 3 = (y₀ - y₁) * (y₀ ^ 2 + y₀ * y₁ + y₁ ^ 2) := by grind
  have d2 : a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2 = (a₀ - a₁) * y₀ ^ 2 + a₁ * ((y₀ - y₁) * (y₀ + y₁)) := by grind
  have hy0 : 0 ≤ y₀ := by omega
  have ha0 : 0 ≤ a₀ := by omega
  have q : 0 ≤ y₀ ^ 2 + y₀ * y₁ + y₁ ^ 2 := by
    have := sq y₀; have := sq y₁; have := Int.mul_nonneg hy0 hy1; omega
  have D3 : 0 ≤ y₀ ^ 3 - y₁ ^ 3 := by rw [d3]; exact Int.mul_nonneg (by omega) q
  have D2 : 0 ≤ a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2 := by
    rw [d2]
    have := Int.mul_nonneg (by omega : (0:Int) ≤ a₀ - a₁) (sq y₀)
    have := Int.mul_nonneg ha1 (Int.mul_nonneg (by omega : (0:Int) ≤ y₀ - y₁) (by omega : (0:Int) ≤ y₀ + y₁))
    omega
  have F1 := Int.mul_nonneg (Int.mul_nonneg ha0 hy1) D3
  have F2 := Int.mul_nonneg (Int.mul_nonneg ha1 hy0) D3
  have F3 := Int.mul_nonneg (Int.mul_nonneg hy0 hy1) D2
  have i1 : (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 - (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2 = (a₀ * y₁ - a₁ * y₀) ^ 2 * (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) := by grind
  have hF : 0 ≤ (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) := by omega
  have hP := Int.mul_nonneg (sq (a₀ * y₁ - a₁ * y₀)) hF
  refine ⟨i1, by omega, fun pa1 py1 py => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have D3' : 0 < y₀ ^ 3 - y₁ ^ 3 := by
      rw [d3]
      have := Int.mul_pos (by omega : (0:Int) < y₀) py1
      have := sq y₀
      have := sq y₁
      exact Int.mul_pos (by omega) (by omega)
    have F2' := Int.mul_pos (Int.mul_pos pa1 (by omega : (0:Int) < y₀)) D3'
    have hFp : 0 < (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) := by omega
    have hz : (a₀ * y₁ - a₁ * y₀) ^ 2 * (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) = 0 := by omega
    rcases Int.mul_eq_zero.mp hz with h' | h'
    · have := sqz _ h'
      omega
    · omega
  · have h0 : a₀ * y₁ - a₁ * y₀ = 0 := by omega
    have h00 : (a₀ * y₁ - a₁ * y₀) ^ 2 = 0 := by rw [h0]; decide
    rw [h00, Int.zero_mul] at i1
    omega
