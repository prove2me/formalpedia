-- Prove2me | solution 2 for OV96.lagrange_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:16:08.088704+00:00
-- url     : https://prove2.me/submissions/e96401df-33d8-446d-9ef2-4bbbebf1f9b6

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_16.hex_e9.Thm_OV96_int_sq_nonneg

open OV96

theorem solution (u v A B C : Int) (hAB : C * C ≤ A * B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (u * v + C) * (u * v + C) ≤ (u * u + A) * (v * v + B) := by
  -- Want: u^2 B + v^2 A - 2 u v C + (A B - C^2) >= 0.
  -- Multiply by A (if A > 0): (A v - u C)^2 + u^2 (A B - C^2) + A (A B - C^2) >= 0!
  rcases Int.lt_or_eq_of_le hA with hApos | hAzero
  · have hmul : 0 ≤ A * ((u * u + A) * (v * v + B) - (u * v + C) * (u * v + C)) := by
      have hid : A * ((u * u + A) * (v * v + B) - (u * v + C) * (u * v + C)) =
          (A * v - u * C) * (A * v - u * C) + u * u * (A * B - C * C) + A * (A * B - C * C) := by
        -- Pure ring normalization via Int laws:
        have e1 : (u * u + A) * (v * v + B) - (u * v + C) * (u * v + C) =
            u * u * B + A * (v * v) - 2 * u * v * C + (A * B - C * C) := by
          have p1 : (u * u + A) * (v * v + B) = u * u * (v * v) + u * u * B + A * (v * v) + A * B := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
          have p2 : (u * v + C) * (u * v + C) = u * v * (u * v) + 2 * (u * v * C) + C * C := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
            have : C * (u * v) = u * v * C := Int.mul_comm C (u * v)
            omega
          have p3 : u * u * (v * v) = u * v * (u * v) := by
            calc u * u * (v * v) = u * (u * (v * v)) := by rw [Int.mul_assoc]
              _ = u * ((u * v) * v) := by rw [Int.mul_assoc]
              _ = u * (v * (u * v)) := by rw [Int.mul_comm (u * v) v]
              _ = u * v * (u * v) := by rw [← Int.mul_assoc]
          have p4 : 2 * (u * v * C) = 2 * u * v * C := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          omega
        rw [e1]
        have lhs1 : A * (u * u * B + A * (v * v) - 2 * u * v * C + (A * B - C * C)) =
            A * (u * u * B) + A * (A * (v * v)) - A * (2 * u * v * C) + A * (A * B - C * C) := by
          rw [Int.mul_add, Int.mul_sub, Int.mul_add]
        have rhs1 : (A * v - u * C) * (A * v - u * C) =
            A * v * (A * v) - 2 * (A * v * (u * C)) + u * C * (u * C) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have : u * C * (A * v) = A * v * (u * C) := Int.mul_comm _ _
          omega
        have rhs2 : u * u * (A * B - C * C) = u * u * (A * B) - u * u * (C * C) := by
          rw [Int.mul_sub]
        have m1 : A * (u * u * B) = u * u * (A * B) := by
          calc A * (u * u * B) = (A * (u * u)) * B := by rw [← Int.mul_assoc]
            _ = (u * u * A) * B := by rw [Int.mul_comm A (u * u)]
            _ = u * u * (A * B) := by rw [Int.mul_assoc]
        have m2 : A * (A * (v * v)) = A * v * (A * v) := by
          calc A * (A * (v * v)) = (A * A) * (v * v) := by rw [← Int.mul_assoc]
            _ = A * (A * v * v) := by rw [Int.mul_assoc, Int.mul_assoc]
            _ = A * (v * (A * v)) := by rw [Int.mul_comm (A * v) v]
            _ = A * v * (A * v) := by rw [← Int.mul_assoc]
        have m3 : A * (2 * u * v * C) = 2 * (A * v * (u * C)) := by
          calc A * (2 * u * v * C) = A * (2 * (u * v * C)) := by rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
            _ = 2 * (A * (u * v * C)) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
            _ = 2 * (A * (v * (u * C))) := by
              congr 1; congr 1
              calc u * v * C = v * u * C := by rw [Int.mul_comm u v]
                _ = v * (u * C) := by rw [Int.mul_assoc]
            _ = 2 * (A * v * (u * C)) := by rw [← Int.mul_assoc A v (u * C)]
        have m4 : u * C * (u * C) = u * u * (C * C) := by
          calc u * C * (u * C) = u * (C * (u * C)) := by rw [Int.mul_assoc]
            _ = u * (u * C * C) := by rw [Int.mul_comm C (u * C)]
            _ = u * (u * (C * C)) := by rw [Int.mul_assoc]
            _ = u * u * (C * C) := by rw [← Int.mul_assoc]
        omega
      rw [hid]
      have s1 := int_sq_nonneg (A * v - u * C)
      have s2 := Int.mul_nonneg (int_sq_nonneg u) (by omega : 0 ≤ A * B - C * C)
      have s3 := Int.mul_nonneg (by omega : 0 ≤ A) (by omega : 0 ≤ A * B - C * C)
      omega
    rcases Int.le_total ((u * v + C) * (u * v + C)) ((u * u + A) * (v * v + B)) with hle | hge
    · exact hle
    · rcases Int.lt_or_eq_of_le hge with hgt | heq
      · have hneg : (u * u + A) * (v * v + B) - (u * v + C) * (u * v + C) < 0 := by omega
        have hprod : A * ((u * u + A) * (v * v + B) - (u * v + C) * (u * v + C)) < 0 :=
          Int.mul_neg_of_pos_of_neg hApos hneg
        omega
      · omega
  · -- A = 0 implies C^2 <= 0 so C = 0
    subst hAzero
    have hC0 : C = 0 := by
      have hsq := int_sq_nonneg C
      have hcz : C * C = 0 := by omega
      rcases Int.mul_eq_zero.mp hcz with h | h <;> exact h
    subst hC0
    have p1 : (u * v + 0) * (u * v + 0) = u * u * (v * v) := by
      simp only [Int.add_zero]
      calc u * v * (u * v) = u * (v * (u * v)) := by rw [Int.mul_assoc]
        _ = u * ((u * v) * v) := by rw [Int.mul_comm v (u * v)]
        _ = u * (u * (v * v)) := by rw [Int.mul_assoc]
        _ = u * u * (v * v) := by rw [← Int.mul_assoc]
    have p2 : (u * u + 0) * (v * v + B) = u * u * (v * v) + u * u * B := by
      simp only [Int.add_zero]; rw [Int.mul_add]
    have hnn := Int.mul_nonneg (int_sq_nonneg u) hB
    omega
