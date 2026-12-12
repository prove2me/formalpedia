-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.mordell_shapiro_n4_cauchy_schwarz_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:14:40.227486+00:00
-- url     : https://prove2.me/submissions/211c8b20-b531-455e-b77f-862b74501100

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (a b c d : Int) :
    (a + b + c + d) ^ 2 - 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      = (a - c) ^ 2 + (b - d) ^ 2 ∧
    2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b)) ≤ (a + b + c + d) ^ 2 ∧
    ((a + b + c + d) ^ 2 = 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      ↔ a = c ∧ b = d) := by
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
  have i1 : (a + b + c + d) ^ 2 - 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      = (a - c) ^ 2 + (b - d) ^ 2 := by grind
  have s1 := sq (a - c)
  have s2 := sq (b - d)
  refine ⟨i1, by omega, ⟨fun h => ?_, fun ⟨h1, h2⟩ => by subst h1; subst h2; grind⟩⟩
  have q1 := sqz _ (by omega : (a - c) ^ 2 = 0)
  have q2 := sqz _ (by omega : (b - d) ^ 2 = 0)
  omega
