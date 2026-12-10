-- Prove2me | solution 1 for YM191Core.thm4_allN_ge6_casimir_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:36:29.3824+00:00
-- url     : https://prove2.me/submissions/5067c055-6519-4182-b682-22d2e6fb22cb

import Theorems.hex_57.hex_af.Thm_YM191Core_add_assoc_c
import Theorems.hex_e2.hex_ae.Thm_YM191Core_add_swap_mid
import Theorems.hex_b9.hex_9d.Thm_YM191Core_left_distrib_c
import Theorems.hex_bb.hex_74.Thm_YM191Core_mul_assoc_c
import Theorems.hex_2c.hex_65.Thm_YM191Core_mul_comm_c
import Theorems.hex_67.hex_ef.Thm_YM191Core_right_distrib_c
import Theorems.hex_7c.hex_cb.Thm_YM191Core_three_mul_c
import Theorems.hex_0e.hex_dc.Thm_YM191Core_two_mul_c

open YM191Core

theorem solution (k : Nat) :
    let N := k + 6
    (2 * (N + 1) * (k + 4) + (N + 1) * (k + 1) = 3 * (N + 1) * (k + 3)) ∧
    (3 * (N + 1) * (k + 3) + (4 * N + 8) + (2 * N + 1) = 3 * (N * N)) ∧
    (3 * (N + 1) * (k + 3) + 6 * N + 9 = 3 * (N * N)) := by
  dsimp only
  -- Common polynomial expansions in k:
  have hbase : 3 * (k + 7) * (k + 3) = 3 * (k * k) + 30 * k + 63 := by
    calc 3 * (k + 7) * (k + 3)
      _ = (3 * k + 21) * (k + 3) := congrArg (· * (k + 3)) (left_distrib_c 3 k 7)
      _ = (3 * k + 21) * k + (3 * k + 21) * 3 := left_distrib_c (3 * k + 21) k 3
      _ = (3 * k * k + 21 * k) + (3 * k * 3 + 63) := by rw [right_distrib_c, right_distrib_c]
      _ = (3 * (k * k) + 21 * k) + (9 * k + 63) := by
        have h1 : 3 * k * k = 3 * (k * k) := mul_assoc_c 3 k k
        have h2 : 3 * k * 3 = 9 * k := by
          calc 3 * k * 3 = 3 * (3 * k) := mul_comm_c (3 * k) 3
            _ = (3 * 3) * k := (mul_assoc_c 3 3 k).symm
            _ = 9 * k := rfl
        rw [h1, h2]
      _ = (3 * (k * k) + (21 * k + 9 * k)) + 63 := by
        rw [add_assoc_c (3 * (k * k)) (21 * k), ← add_assoc_c (21 * k) (9 * k) 63, ← add_assoc_c]
      _ = 3 * (k * k) + 30 * k + 63 := by rw [← right_distrib_c 21 9 k]
  have hsq : 3 * ((k + 6) * (k + 6)) = 3 * (k * k) + 36 * k + 108 := by
    have sq : (k + 6) * (k + 6) = k * k + 12 * k + 36 := by
      calc (k + 6) * (k + 6) = (k + 6) * k + (k + 6) * 6 := left_distrib_c (k + 6) k 6
        _ = (k * k + 6 * k) + (k * 6 + 36) := by rw [right_distrib_c, right_distrib_c]
        _ = (k * k + 6 * k) + (6 * k + 36) := by rw [mul_comm_c k 6]
        _ = k * k + (6 * k + 6 * k) + 36 := by
          rw [add_assoc_c (k * k) (6 * k), ← add_assoc_c (6 * k) (6 * k) 36, ← add_assoc_c]
        _ = k * k + 12 * k + 36 := by rw [← right_distrib_c 6 6 k]
    rw [sq, left_distrib_c, left_distrib_c, ← mul_assoc_c 3 12 k]
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a): 2*(k+7)*(k+4) + (k+7)*(k+1) = 3*(k+7)*(k+3)
    have ha : ∀ a : Nat, 2 * a * (k + 4) + a * (k + 1) = 3 * a * (k + 3) := fun a => by
      calc 2 * a * (k + 4) + a * (k + 1)
        _ = a * (2 * (k + 4)) + a * (k + 1) := by
          rw [mul_comm_c 2 a, mul_assoc_c a 2 (k + 4)]
        _ = a * (2 * (k + 4) + (k + 1)) := (left_distrib_c a _ _).symm
        _ = a * (3 * (k + 3)) := by
          apply congrArg (a * ·)
          rw [left_distrib_c 2 k 4, left_distrib_c 3 k 3]
          rw [add_swap_mid (2 * k) 8 k 1]
          have h3k : 2 * k + k = 3 * k := by rw [two_mul_c, three_mul_c]
          rw [h3k]
        _ = 3 * a * (k + 3) := by rw [← mul_assoc_c a 3 (k + 3), mul_comm_c a 3]
    exact ha (k + 7)
  · -- Part (b): (3*k^2 + 30*k + 63) + (4*k + 32) + (2*k + 13) = 3*k^2 + 36*k + 108
    change 3 * (k + 7) * (k + 3) + (4 * (k + 6) + 8) + (2 * (k + 6) + 1) = 3 * ((k + 6) * (k + 6))
    rw [hbase, hsq, left_distrib_c 4 k 6, left_distrib_c 2 k 6, add_assoc_c (4 * k), add_assoc_c (2 * k)]
    calc (3 * (k * k) + 30 * k + 63) + (4 * k + 32) + (2 * k + 13)
      _ = (3 * (k * k) + 30 * k + 63) + ((4 * k + 32) + (2 * k + 13)) := add_assoc_c _ _ _
      _ = (3 * (k * k) + 30 * k + 63) + ((4 * k + 2 * k) + (32 + 13)) := by
        rw [add_swap_mid (4 * k) 32 (2 * k) 13]
      _ = (3 * (k * k) + 30 * k + 63) + (6 * k + 45) := by rw [← right_distrib_c 4 2 k]
      _ = (3 * (k * k) + 30 * k + 6 * k) + (63 + 45) := add_swap_mid _ 63 (6 * k) 45
      _ = (3 * (k * k) + (30 * k + 6 * k)) + 108 := by rw [add_assoc_c (3 * (k * k))]
      _ = 3 * (k * k) + 36 * k + 108 := by rw [← right_distrib_c 30 6 k]
  · -- Part (c): (3*k^2 + 30*k + 63) + (6*k + 36) + 9 = 3*k^2 + 36*k + 108
    change 3 * (k + 7) * (k + 3) + 6 * (k + 6) + 9 = 3 * ((k + 6) * (k + 6))
    rw [hbase, hsq, left_distrib_c 6 k 6]
    calc (3 * (k * k) + 30 * k + 63) + (6 * k + 36) + 9
      _ = (3 * (k * k) + 30 * k + 63) + (6 * k + (36 + 9)) := by
        rw [add_assoc_c _ (6 * k + 36) 9, add_assoc_c (6 * k) 36 9]
      _ = (3 * (k * k) + 30 * k + 6 * k) + (63 + 45) := add_swap_mid _ 63 (6 * k) 45
      _ = (3 * (k * k) + (30 * k + 6 * k)) + 108 := by rw [add_assoc_c (3 * (k * k))]
      _ = 3 * (k * k) + 36 * k + 108 := by rw [← right_distrib_c 30 6 k]
