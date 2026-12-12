-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.muirhead_degree3_partition_lattice_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:14:45.603248+00:00
-- url     : https://prove2.me/submissions/d20669fc-64cb-4e3c-87dc-316d94283bc4

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m300 := 2 * (x ^ 3 + y ^ 3 + z ^ 3);
    let m210 := x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2;
    let m111 := 6 * x * y * z;
    m300 - m210 = (x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2 ∧
    m210 ≤ m300 ∧
    (m300 = m210 ↔ x = y ∧ y = z) ∧
    m210 - m111 = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 ∧
    m111 ≤ m210 ∧
    (m210 = m111 ↔ x = y ∧ y = z) := by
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
  intro m300 m210 m111
  have i1 : m300 - m210 = (x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2 := by grind
  have i2 : m210 - m111 = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by grind
  have s1 := Int.mul_nonneg (by omega : (0:Int) ≤ x + y) (sq (x - y))
  have s2 := Int.mul_nonneg (by omega : (0:Int) ≤ y + z) (sq (y - z))
  have s3 := Int.mul_nonneg (by omega : (0:Int) ≤ z + x) (sq (z - x))
  have r1 := Int.mul_nonneg (by omega : (0:Int) ≤ x) (sq (y - z))
  have r2 := Int.mul_nonneg (by omega : (0:Int) ≤ y) (sq (z - x))
  have r3 := Int.mul_nonneg (by omega : (0:Int) ≤ z) (sq (x - y))
  refine ⟨i1, by omega, ⟨fun h => ?_, fun ⟨h1, h2⟩ => by subst h1; subst h2; grind⟩, i2, by omega,
    ⟨fun h => ?_, fun ⟨h1, h2⟩ => by subst h1; subst h2; grind⟩⟩
  · have q1 := pz _ _ (by omega) (by omega : (x + y) * (x - y) ^ 2 = 0)
    have q2 := pz _ _ (by omega) (by omega : (y + z) * (y - z) ^ 2 = 0)
    omega
  · have q1 := pz _ _ hz (by omega : z * (x - y) ^ 2 = 0)
    have q2 := pz _ _ hx (by omega : x * (y - z) ^ 2 = 0)
    omega
