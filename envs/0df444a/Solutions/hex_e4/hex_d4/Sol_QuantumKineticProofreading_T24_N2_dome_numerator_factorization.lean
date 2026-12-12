-- Prove2me | solution 1 for QuantumKineticProofreading.T24_N2_dome_numerator_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:41:51.255258+00:00
-- url     : https://prove2.me/submissions/53504755-2f36-421f-bfe6-1ef91964bc55

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_7c.hex_d3.Thm_QuantumKineticProofreading_mul_lin2
import Theorems.hex_78.hex_21.Thm_QuantumKineticProofreading_mul_quad_lin2
import Theorems.hex_c8.hex_d7.Thm_QuantumKineticProofreading_mul_quad_quad2

open QuantumKineticProofreading

theorem solution (f g gphi : Int) :
    (2 * f * gphi + 3 * g) * (2 * f * g + 2 * f * gphi + g) *
      (2 * f * (g * g) + 4 * f * g * gphi + 2 * f * (gphi * gphi) + 4 * (g * g) + 3 * g * gphi) -
    (3 * g + 2 * gphi) * (f * g + 2 * f * gphi + 2 * g) *
      (3 * (f * f) * g * gphi + 2 * (f * f) * (gphi * gphi) + 4 * f * (g * g) + 4 * f * g * gphi + 2 * (g * g)) =
    g * gphi * (1 - f) *
      ((f * f) * (g * g) + 6 * (f * f) * g * gphi + 4 * (f * f) * (gphi * gphi) +
       7 * f * (g * g) + 6 * f * g * gphi + g * g) := by
  have hL1a : 2 * f * gphi + 3 * g = 3 * g + (2 * f) * gphi := by omega
  have hL1b : 2 * f * g + 2 * f * gphi + g = (2 * f + 1) * g + (2 * f) * gphi := by
    rw [Int.add_mul, Int.one_mul]; omega
  have hL1c : 2 * f * (g * g) + 4 * f * g * gphi + 2 * f * (gphi * gphi) + 4 * (g * g) + 3 * g * gphi =
      (2 * f + 4) * (g * g) + (4 * f + 3) * (g * gphi) + (2 * f) * (gphi * gphi) := by
    rw [Int.add_mul, Int.add_mul]; simp only [Int.mul_assoc]; omega
  have hR1b : f * g + 2 * f * gphi + 2 * g = (f + 2) * g + (2 * f) * gphi := by
    rw [Int.add_mul]; omega
  have hR1c : 3 * (f * f) * g * gphi + 2 * (f * f) * (gphi * gphi) + 4 * f * (g * g) + 4 * f * g * gphi + 2 * (g * g) =
      (4 * f + 2) * (g * g) + (3 * (f * f) + 4 * f) * (g * gphi) + (2 * (f * f)) * (gphi * gphi) := by
    rw [Int.add_mul, Int.add_mul]; simp only [Int.mul_assoc]; omega
  rw [hL1a, hL1b, hL1c, hR1b, hR1c, mul_lin2, mul_lin2, mul_quad_quad2, mul_quad_quad2]
  have hRHS : g * gphi * (1 - f) *
      ((f * f) * (g * g) + 6 * (f * f) * g * gphi + 4 * (f * f) * (gphi * gphi) +
       7 * f * (g * g) + 6 * f * g * gphi + g * g) =
      ((1 - f) * (f * f + 7 * f + 1)) * (g * g * g * gphi) +
      ((1 - f) * (6 * (f * f) + 6 * f)) * (g * g * gphi * gphi) +
      ((1 - f) * (4 * (f * f))) * (g * gphi * gphi * gphi) := by
    have t1 : g * gphi * (1 - f) * ((f * f) * (g * g)) = ((1 - f) * (f * f)) * (g * g * g * gphi) := by ac_rfl
    have t2 : g * gphi * (1 - f) * (6 * (f * f) * g * gphi) = ((1 - f) * (6 * (f * f))) * (g * g * gphi * gphi) := by ac_rfl
    have t3 : g * gphi * (1 - f) * (4 * (f * f) * (gphi * gphi)) = ((1 - f) * (4 * (f * f))) * (g * gphi * gphi * gphi) := by ac_rfl
    have t4 : g * gphi * (1 - f) * (7 * f * (g * g)) = ((1 - f) * (7 * f)) * (g * g * g * gphi) := by ac_rfl
    have t5 : g * gphi * (1 - f) * (6 * f * g * gphi) = ((1 - f) * (6 * f)) * (g * g * gphi * gphi) := by ac_rfl
    have t6 : g * gphi * (1 - f) * (g * g) = ((1 - f) * 1) * (g * g * g * gphi) := by
      rw [Int.mul_one]; ac_rfl
    simp only [Int.mul_add, Int.add_mul, t1, t2, t3, t4, t5, t6]
    omega
  rw [hRHS]
  have hf2 : 2 * f * (2 * f) = 4 * (f * f) := by
    rw [Int.mul_assoc, Int.mul_left_comm f 2 f, ← Int.mul_assoc]; rfl
  have hf3 : 3 * (2 * f) + 2 * f * (2 * f + 1) = 4 * (f * f) + 8 * f := by
    rw [Int.mul_add, Int.mul_one, hf2]; omega
  have h3a : 3 * (2 * f + 1) = 6 * f + 3 := by omega
  have h3b : 3 * (f + 2) = 3 * f + 6 := by omega
  have h2b : 3 * (2 * f) + 2 * (f + 2) = 8 * f + 4 := by omega
  have h2c : 2 * (2 * f) = 4 * f := by omega
  have hc4 : 3 * (2 * f + 1) * (2 * f + 4) - 3 * (f + 2) * (4 * f + 2) = 0 := by
    rw [h3a, h3b]
    have m1 : (6 * f + 3 * 1) * (2 * f + 4 * 1) = 12 * (f * f) + 30 * (f * 1) + 12 * (1 * 1) := by rw [mul_lin2]; rfl
    have m2 : (3 * f + 6 * 1) * (4 * f + 2 * 1) = 12 * (f * f) + 30 * (f * 1) + 12 * (1 * 1) := by rw [mul_lin2]; rfl
    simp only [Int.mul_one] at m1 m2
    rw [m1, m2]; omega
  have hc3 : (3 * (2 * f + 1) * (4 * f + 3) + (3 * (2 * f) + 2 * f * (2 * f + 1)) * (2 * f + 4)) -
             (3 * (f + 2) * (3 * (f * f) + 4 * f) + (3 * (2 * f) + 2 * (f + 2)) * (4 * f + 2)) =
             (1 - f) * (f * f + 7 * f + 1) := by
    rw [h3a, h3b, hf3, h2b]
    have m1 : (6 * f + 3 * 1) * (4 * f + 3 * 1) = 24 * (f * f) + 30 * (f * 1) + 9 * (1 * 1) := by rw [mul_lin2]; rfl
    have m2 : (4 * (f * f) + 8 * (f * 1) + 0 * (1 * 1)) * (2 * f + 4 * 1) =
        8 * (f * f * f) + 32 * (f * f * 1) + 32 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have m3 : (3 * (f * f) + 4 * (f * 1) + 0 * (1 * 1)) * (3 * f + 6 * 1) =
        9 * (f * f * f) + 30 * (f * f * 1) + 24 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have m4 : (8 * f + 4 * 1) * (4 * f + 2 * 1) = 32 * (f * f) + 32 * (f * 1) + 8 * (1 * 1) := by rw [mul_lin2]; rfl
    have mr : (1 * (f * f) + 7 * (f * 1) + 1 * (1 * 1)) * ((-1) * f + 1 * 1) =
        (-1) * (f * f * f) + (-6) * (f * f * 1) + 6 * (f * 1 * 1) + 1 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    simp only [Int.mul_one] at m1 m4
    simp only [Int.mul_one, Int.add_zero] at m2 m3
    simp only [Int.mul_one, Int.one_mul] at mr
    have s1 : (6 * f + 3) * (4 * f + 3) = 24 * (f * f) + 30 * f + 9 := m1
    have s2 : (4 * (f * f) + 8 * f) * (2 * f + 4) = 8 * (f * f * f) + 32 * (f * f) + 32 * f := m2
    have s3 : (3 * f + 6) * (3 * (f * f) + 4 * f) = 9 * (f * f * f) + 30 * (f * f) + 24 * f := by rw [Int.mul_comm]; exact m3
    have s4 : (8 * f + 4) * (4 * f + 2) = 32 * (f * f) + 32 * f + 8 := m4
    have sr : (1 - f) * (f * f + 7 * f + 1) = (-1) * (f * f * f) + (-6) * (f * f) + 6 * f + 1 := by
      rw [Int.mul_comm]; have : (1 - f) = (-1) * f + 1 := by omega
      rw [this]; exact mr
    rw [s1, s2, s3, s4, sr]; omega
  have hc2 : (3 * (2 * f + 1) * (2 * f) + (3 * (2 * f) + 2 * f * (2 * f + 1)) * (4 * f + 3) + 2 * f * (2 * f) * (2 * f + 4)) -
             (3 * (f + 2) * (2 * (f * f)) + (3 * (2 * f) + 2 * (f + 2)) * (3 * (f * f) + 4 * f) + 2 * (2 * f) * (4 * f + 2)) =
             (1 - f) * (6 * (f * f) + 6 * f) := by
    rw [h3a, h3b, hf3, hf2, h2b, h2c]
    have m1 : (6 * f + 3 * 1) * (2 * f + 0 * 1) = 12 * (f * f) + 6 * (f * 1) + 0 * (1 * 1) := by rw [mul_lin2]; rfl
    have m2 : (4 * (f * f) + 8 * (f * 1) + 0 * (1 * 1)) * (4 * f + 3 * 1) =
        16 * (f * f * f) + 44 * (f * f * 1) + 24 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have m3 : (4 * (f * f) + 0 * (f * 1) + 0 * (1 * 1)) * (2 * f + 4 * 1) =
        8 * (f * f * f) + 16 * (f * f * 1) + 0 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have m4 : (2 * (f * f) + 0 * (f * 1) + 0 * (1 * 1)) * (3 * f + 6 * 1) =
        6 * (f * f * f) + 12 * (f * f * 1) + 0 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have m5 : (3 * (f * f) + 4 * (f * 1) + 0 * (1 * 1)) * (8 * f + 4 * 1) =
        24 * (f * f * f) + 44 * (f * f * 1) + 16 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have m6 : (4 * f + 0 * 1) * (4 * f + 2 * 1) = 16 * (f * f) + 8 * (f * 1) + 0 * (1 * 1) := by rw [mul_lin2]; rfl
    have mr : (6 * (f * f) + 6 * (f * 1) + 0 * (1 * 1)) * ((-1) * f + 1 * 1) =
        (-6) * (f * f * f) + 0 * (f * f * 1) + 6 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    simp only [Int.mul_one, Int.zero_mul, Int.add_zero] at m1 m2 m3 m4 m5 m6 mr
    have s4 : (3 * f + 6) * (2 * (f * f)) = 6 * (f * f * f) + 12 * (f * f) := by rw [Int.mul_comm]; exact m4
    have s5 : (8 * f + 4) * (3 * (f * f) + 4 * f) = 24 * (f * f * f) + 44 * (f * f) + 16 * f := by rw [Int.mul_comm]; exact m5
    have sr : (1 - f) * (6 * (f * f) + 6 * f) = (-6) * (f * f * f) + 6 * f := by
      rw [Int.mul_comm]; have : (1 - f) = (-1) * f + 1 := by omega
      rw [this]; exact mr
    rw [m1, m2, m3, s4, s5, m6, sr]; omega
  have hc1 : ((3 * (2 * f) + 2 * f * (2 * f + 1)) * (2 * f) + 2 * f * (2 * f) * (4 * f + 3)) -
             ((3 * (2 * f) + 2 * (f + 2)) * (2 * (f * f)) + 2 * (2 * f) * (3 * (f * f) + 4 * f)) =
             (1 - f) * (4 * (f * f)) := by
    rw [hf3, hf2, h2b, h2c]
    have m1 : (4 * (f * f) + 8 * (f * 1) + 0 * (1 * 1)) * (2 * f + 0 * 1) =
        8 * (f * f * f) + 16 * (f * f * 1) + 0 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have m2 : (4 * (f * f) + 0 * (f * 1) + 0 * (1 * 1)) * (4 * f + 3 * 1) =
        16 * (f * f * f) + 12 * (f * f * 1) + 0 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have m3 : (2 * (f * f) + 0 * (f * 1) + 0 * (1 * 1)) * (8 * f + 4 * 1) =
        16 * (f * f * f) + 8 * (f * f * 1) + 0 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have m4 : (3 * (f * f) + 4 * (f * 1) + 0 * (1 * 1)) * (4 * f + 0 * 1) =
        12 * (f * f * f) + 16 * (f * f * 1) + 0 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    have mr : (4 * (f * f) + 0 * (f * 1) + 0 * (1 * 1)) * ((-1) * f + 1 * 1) =
        (-4) * (f * f * f) + 4 * (f * f * 1) + 0 * (f * 1 * 1) + 0 * (1 * 1 * 1) := by rw [mul_quad_lin2]; rfl
    simp only [Int.mul_one, Int.zero_mul, Int.add_zero] at m1 m2 m3 m4 mr
    have s3 : (8 * f + 4) * (2 * (f * f)) = 16 * (f * f * f) + 8 * (f * f) := by rw [Int.mul_comm]; exact m3
    have s4 : (4 * f) * (3 * (f * f) + 4 * f) = 12 * (f * f * f) + 16 * (f * f) := by rw [Int.mul_comm]; exact m4
    have sr : (1 - f) * (4 * (f * f)) = (-4) * (f * f * f) + 4 * (f * f) := by
      rw [Int.mul_comm]; have : (1 - f) = (-1) * f + 1 := by omega
      rw [this]; exact mr
    rw [m1, m2, s3, s4, sr]; omega
  have hc0 : 2 * f * (2 * f) * (2 * f) - 2 * (2 * f) * (2 * (f * f)) = 0 := by
    rw [hf2, h2c]
    have : 4 * (f * f) * (2 * f) = 4 * f * (2 * (f * f)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    omega
  have hcomb :
      (3 * (2 * f + 1) * (2 * f + 4) - 3 * (f + 2) * (4 * f + 2)) * (g * g * g * g) +
      ((3 * (2 * f + 1) * (4 * f + 3) + (3 * (2 * f) + 2 * f * (2 * f + 1)) * (2 * f + 4)) -
       (3 * (f + 2) * (3 * (f * f) + 4 * f) + (3 * (2 * f) + 2 * (f + 2)) * (4 * f + 2))) * (g * g * g * gphi) +
      ((3 * (2 * f + 1) * (2 * f) + (3 * (2 * f) + 2 * f * (2 * f + 1)) * (4 * f + 3) + 2 * f * (2 * f) * (2 * f + 4)) -
       (3 * (f + 2) * (2 * (f * f)) + (3 * (2 * f) + 2 * (f + 2)) * (3 * (f * f) + 4 * f) + 2 * (2 * f) * (4 * f + 2))) * (g * g * gphi * gphi) +
      (((3 * (2 * f) + 2 * f * (2 * f + 1)) * (2 * f) + 2 * f * (2 * f) * (4 * f + 3)) -
       ((3 * (2 * f) + 2 * (f + 2)) * (2 * (f * f)) + 2 * (2 * f) * (3 * (f * f) + 4 * f))) * (g * gphi * gphi * gphi) +
      (2 * f * (2 * f) * (2 * f) - 2 * (2 * f) * (2 * (f * f))) * (gphi * gphi * gphi * gphi) =
      ((1 - f) * (f * f + 7 * f + 1)) * (g * g * g * gphi) +
      ((1 - f) * (6 * (f * f) + 6 * f)) * (g * g * gphi * gphi) +
      ((1 - f) * (4 * (f * f))) * (g * gphi * gphi * gphi) := by
    rw [hc4, hc3, hc2, hc1, hc0]
    simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
  have hsub : ∀ a b c d e u v w x y : Int,
      (a - u) + (b - v) + (c - w) + (d - x) + (e - y) = (a + b + c + d + e) - (u + v + w + x + y) := by
    intros; omega
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, hsub] at hcomb
  exact hcomb
