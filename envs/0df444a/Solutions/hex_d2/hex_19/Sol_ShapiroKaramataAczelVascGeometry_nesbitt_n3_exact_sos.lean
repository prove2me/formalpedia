-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.nesbitt_n3_exact_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:14:42.332643+00:00
-- url     : https://prove2.me/submissions/b8bb23f8-8aee-431d-b649-287e6e48a0de

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        - 3 * (a + b) * (b + c) * (c + a)
      = (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 ∧
    3 * (a + b) * (b + c) * (c + a)
      ≤ 2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c)) ∧
    (2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        = 3 * (a + b) * (b + c) * (c + a) ↔ a = b ∧ b = c) := by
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
  have i1 : 2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        - 3 * (a + b) * (b + c) * (c + a)
      = (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 := by grind
  have s1 := Int.mul_nonneg (by omega : (0:Int) ≤ a + b) (sq (a - b))
  have s2 := Int.mul_nonneg (by omega : (0:Int) ≤ b + c) (sq (b - c))
  have s3 := Int.mul_nonneg (by omega : (0:Int) ≤ c + a) (sq (c - a))
  refine ⟨i1, by omega, ⟨fun h => ?_, fun ⟨h1, h2⟩ => by subst h1; subst h2; grind⟩⟩
  have q1 := pz _ _ (by omega) (by omega : (a + b) * (a - b) ^ 2 = 0)
  have q2 := pz _ _ (by omega) (by omega : (b + c) * (b - c) ^ 2 = 0)
  omega
