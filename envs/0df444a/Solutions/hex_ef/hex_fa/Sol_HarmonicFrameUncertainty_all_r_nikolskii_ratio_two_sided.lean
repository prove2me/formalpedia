-- Prove2me | solution 1 for HarmonicFrameUncertainty.all_r_nikolskii_ratio_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:43:02.476126+00:00
-- url     : https://prove2.me/submissions/09e78547-aee7-4cf3-997b-6deb433c0116

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_2f.hex_15.Thm_HarmonicFrameUncertainty_all_r_discrete_integral_lower
import Theorems.hex_03.hex_96.Thm_HarmonicFrameUncertainty_all_r_discrete_integral_upper

open HarmonicFrameUncertainty

theorem solution (r M : Nat) (hr : 1 ≤ r) :
    (2 * r + 1) * (2 * M) ^ (2 * r) * (2 * powSum r M) ≤
      (2 * M + 1) ^ (2 * r) * (M ^ (2 * r) * (2 * M + 1)) ∧
    (2 * M + 2 * r + 1) * (M ^ (2 * r) * (2 * M + 1)) ≤
      (2 * r + 1) * (2 * M + 1) * (2 * powSum r M) := by
  constructor
  · have hu := all_r_discrete_integral_upper r M
    have hu' : 2 ^ (2 * r + 1) * (2 * r + 1) * powSum r M ≤ (2 * M + 1) ^ (2 * r + 1) := by omega
    have hmul := Nat.mul_le_mul_right (M ^ (2 * r)) hu'
    have hL : (2 * r + 1) * (2 * M) ^ (2 * r) * (2 * powSum r M) =
        2 ^ (2 * r + 1) * (2 * r + 1) * powSum r M * M ^ (2 * r) := by
      rw [Nat.mul_pow, Nat.pow_succ]
      have a1 : (2 * r + 1) * (2 ^ (2 * r) * M ^ (2 * r)) =
          (2 ^ (2 * r) * (2 * r + 1)) * M ^ (2 * r) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 * r + 1) (2 ^ (2 * r))]
      have a2 : 2 ^ (2 * r) * (2 * r + 1) * 2 = 2 ^ (2 * r) * 2 * (2 * r + 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 * r + 1) 2, ← Nat.mul_assoc]
      calc
        (2 * r + 1) * (2 ^ (2 * r) * M ^ (2 * r)) * (2 * powSum r M)
            = (2 ^ (2 * r) * (2 * r + 1)) * M ^ (2 * r) * (2 * powSum r M) := by rw [a1]
        _ = (2 ^ (2 * r) * (2 * r + 1)) * (2 * powSum r M) * M ^ (2 * r) := by
              rw [Nat.mul_assoc, Nat.mul_comm (M ^ (2 * r)) (2 * powSum r M), ← Nat.mul_assoc]
        _ = (2 ^ (2 * r) * (2 * r + 1) * 2) * powSum r M * M ^ (2 * r) := by
              rw [← Nat.mul_assoc (2 ^ (2 * r) * (2 * r + 1)) 2 (powSum r M)]
        _ = 2 ^ (2 * r) * 2 * (2 * r + 1) * powSum r M * M ^ (2 * r) := by rw [a2]
    have hR : (2 * M + 1) ^ (2 * r + 1) * M ^ (2 * r) =
        (2 * M + 1) ^ (2 * r) * (M ^ (2 * r) * (2 * M + 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 * M + 1) (M ^ (2 * r))]
    rw [hL, ← hR]
    exact hmul
  · have hl := all_r_discrete_integral_lower r hr M
    have hfactor : (2 * M + 2 * r + 1) * M ^ (2 * r) =
        2 * M ^ (2 * r + 1) + (2 * r + 1) * M ^ (2 * r) := by
      have ha : 2 * M + 2 * r + 1 = 2 * M + (2 * r + 1) := by omega
      rw [ha, Nat.add_mul, Nat.mul_assoc 2 M (M ^ (2 * r)), Nat.pow_succ, Nat.mul_comm M (M ^ (2 * r))]
    have hl' : (2 * M + 2 * r + 1) * M ^ (2 * r) ≤ (2 * r + 1) * (2 * powSum r M) := by
      rw [hfactor]
      have hr' : (2 * r + 1) * (2 * powSum r M) = 2 * (2 * r + 1) * powSum r M := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 * r + 1) 2]
      rw [hr']; exact hl
    have hmul := Nat.mul_le_mul_right (2 * M + 1) hl'
    have hL : (2 * M + 2 * r + 1) * (M ^ (2 * r) * (2 * M + 1)) =
        (2 * M + 2 * r + 1) * M ^ (2 * r) * (2 * M + 1) := (Nat.mul_assoc _ _ _).symm
    have hR : (2 * r + 1) * (2 * M + 1) * (2 * powSum r M) =
        (2 * r + 1) * (2 * powSum r M) * (2 * M + 1) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 * M + 1) (2 * powSum r M), ← Nat.mul_assoc]
    rw [hL, hR]
    exact hmul
