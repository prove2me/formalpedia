-- Prove2me | solution 1 for ParityPackingRigidityCore.thm_t2_sharp_parity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:29:50.943208+00:00
-- url     : https://prove2.me/submissions/7beb428b-398a-412e-8511-cf6e0972b1da

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ
import Theorems.hex_d0.hex_9f.Thm_ParityPackingRigidityCore_thm_t2_quartic_pos

open ParityPackingRigidityCore

theorem solution (alpha E k w : Nat)
    (hE : 2 * E ≤ 3 * alpha)
    (hk : 9 * (k * k) ≤ 2 * (E * E * E))
    (hw : w * (w - 1) ≤ 2 * k + 6 * E) :
    3 * w ≤ alpha + 55 := by
  have h4k2 : 4 * (k * k) ≤ 3 * (alpha * alpha * alpha) := by
    have hE3 : (2 * E) * (2 * E) * (2 * E) ≤ (3 * alpha) * (3 * alpha) * (3 * alpha) :=
      Nat.mul_le_mul (Nat.mul_le_mul hE hE) hE
    have h8 : (2 * E) * (2 * E) * (2 * E) = 8 * (E * E * E) := by
      have ha : (2 * E) * (2 * E) = 4 * (E * E) := by
        calc (2 * E) * (2 * E) = 2 * (E * (2 * E)) := Nat.mul_assoc 2 E (2 * E)
          _ = 2 * (2 * (E * E)) := by rw [Nat.mul_left_comm E 2 E]
          _ = 4 * (E * E) := by rw [← Nat.mul_assoc]
      rw [ha]
      calc 4 * (E * E) * (2 * E) = 4 * ((E * E) * (2 * E)) := Nat.mul_assoc 4 (E * E) (2 * E)
        _ = 4 * (2 * ((E * E) * E)) := by rw [Nat.mul_left_comm (E * E) 2 E]
        _ = 8 * (E * E * E) := by rw [← Nat.mul_assoc]
    have h27 : (3 * alpha) * (3 * alpha) * (3 * alpha) = 27 * (alpha * alpha * alpha) := by
      have ha : (3 * alpha) * (3 * alpha) = 9 * (alpha * alpha) := by
        calc (3 * alpha) * (3 * alpha) = 3 * (alpha * (3 * alpha)) := Nat.mul_assoc 3 alpha (3 * alpha)
          _ = 3 * (3 * (alpha * alpha)) := by rw [Nat.mul_left_comm alpha 3 alpha]
          _ = 9 * (alpha * alpha) := by rw [← Nat.mul_assoc]
      rw [ha]
      calc 9 * (alpha * alpha) * (3 * alpha) = 9 * ((alpha * alpha) * (3 * alpha)) := Nat.mul_assoc _ _ _
        _ = 9 * (3 * ((alpha * alpha) * alpha)) := by rw [Nat.mul_left_comm (alpha * alpha) 3 alpha]
        _ = 27 * (alpha * alpha * alpha) := by rw [← Nat.mul_assoc]
    rw [h8, h27] at hE3
    omega
  by_cases h : 3 * w ≤ alpha + 55
  · exact h
  · exfalso
    have hge : alpha + 56 ≤ 3 * w := by omega
    have hge1 : alpha + 53 ≤ 3 * (w - 1) := by omega
    have hprod : (alpha + 56) * (alpha + 53) ≤ (3 * w) * (3 * (w - 1)) :=
      Nat.mul_le_mul hge hge1
    have h9w : (3 * w) * (3 * (w - 1)) = 9 * (w * (w - 1)) := by
      calc (3 * w) * (3 * (w - 1)) = 3 * (w * (3 * (w - 1))) := Nat.mul_assoc 3 w (3 * (w - 1))
        _ = 3 * (3 * (w * (w - 1))) := by rw [Nat.mul_left_comm w 3 (w - 1)]
        _ = 9 * (w * (w - 1)) := by rw [← Nat.mul_assoc]
    have hprod_exp : (alpha + 56) * (alpha + 53) = alpha * alpha + 109 * alpha + 2968 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have h18k : alpha * alpha + 28 * alpha + 2968 ≤ 18 * k := by
      rw [h9w, hprod_exp] at hprod
      omega
    have hsq : (alpha * alpha + 28 * alpha + 2968) * (alpha * alpha + 28 * alpha + 2968) ≤ (18 * k) * (18 * k) :=
      Nat.mul_le_mul h18k h18k
    have h324 : (18 * k) * (18 * k) = 81 * (4 * (k * k)) := by
      calc (18 * k) * (18 * k) = 18 * (k * (18 * k)) := Nat.mul_assoc 18 k (18 * k)
        _ = 18 * (18 * (k * k)) := by rw [Nat.mul_left_comm k 18 k]
        _ = 324 * (k * k) := (Nat.mul_assoc 18 18 (k * k)).symm
        _ = 81 * (4 * (k * k)) := Nat.mul_assoc 81 4 (k * k)
    have hq := thm_t2_quartic_pos alpha
    rw [h324] at hsq
    omega
