-- Prove2me | solution 1 for ShiftedSemigroupCore.wilf_hypercube_global
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:06:43.255391+00:00
-- url     : https://prove2.me/submissions/42cac605-82cf-40e4-9147-514bcb01a889

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_83.hex_43.Thm_ShiftedSemigroupCore_exp2_dominates_linear
import Theorems.hex_e8.hex_75.Thm_ShiftedSemigroupCore_pow_sub_one_bernoulli
import Theorems.hex_2d.hex_51.Thm_ShiftedSemigroupCore_wilf_m2
import Theorems.hex_72.hex_64.Thm_ShiftedSemigroupCore_wilf_m3

open ShiftedSemigroupCore

theorem solution (m d : Nat) (hm : 2 ≤ m) (hd : 3 ≤ d) :
    (m + 1) * d ^ (m + 2) ≤ 2 ^ m * ((m + 1) * (d - 1) * d ^ m + (d - 1) ^ (m + 2)) := by
  by_cases hcase1 : d ≤ 2 ^ m - 2
  · have hd2 : d * d ≤ 2 ^ m * (d - 1) := by
      have h1 : (d + 2) * (d - 1) ≤ 2 ^ m * (d - 1) := Nat.mul_le_mul_right (d - 1) (by omega)
      have h2 : (d + 2) * (d - 1) = d * d + d - 2 := by
        rw [Nat.add_mul]
        have h3 : d * (d - 1) + d = d * d := by
          have h := Nat.mul_add d (d - 1) 1
          have hd1 : d - 1 + 1 = d := by omega
          rw [hd1, Nat.mul_one] at h
          exact h.symm
        omega
      omega
    have hpow : d ^ (m + 2) = d ^ m * (d * d) := by
      simp only [Nat.pow_succ, Nat.mul_assoc]
    have hterm : (m + 1) * d ^ (m + 2) ≤ 2 ^ m * ((m + 1) * (d - 1) * d ^ m) := by
      rw [hpow]
      have hmul := Nat.mul_le_mul_left ((m + 1) * d ^ m) hd2
      have hlhs : (m + 1) * d ^ m * (d * d) = (m + 1) * (d ^ m * (d * d)) := Nat.mul_assoc _ _ _
      have hrhs : (m + 1) * d ^ m * (2 ^ m * (d - 1)) = 2 ^ m * ((m + 1) * (d - 1) * d ^ m) := by
        calc (m + 1) * d ^ m * (2 ^ m * (d - 1))
            = (m + 1) * (d ^ m * (2 ^ m * (d - 1))) := Nat.mul_assoc _ _ _
          _ = (m + 1) * (2 ^ m * (d ^ m * (d - 1))) := by rw [Nat.mul_left_comm (d ^ m)]
          _ = 2 ^ m * ((m + 1) * (d ^ m * (d - 1))) := Nat.mul_left_comm (m + 1) _ _
          _ = 2 ^ m * ((m + 1) * ((d - 1) * d ^ m)) := by rw [Nat.mul_comm (d ^ m) (d - 1)]
          _ = 2 ^ m * ((m + 1) * (d - 1) * d ^ m) := by rw [← Nat.mul_assoc (m + 1)]
      omega
    rw [Nat.mul_add]
    omega
  · by_cases hm2 : m = 2
    · subst hm2; exact wilf_m2 d hd
    · by_cases hm3 : m = 3
      · subst hm3; exact wilf_m3 d hd
      · have hm4 : 4 ≤ m := by omega
        have hd_big : 2 ^ m - 1 ≤ d := by omega
        rcases exp2_dominates_linear m hm4 with ⟨hdom1, hdom2⟩
        have hbern := pow_sub_one_bernoulli d (by omega) (m + 2) (by omega)
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub] at hbern
        have hhalf : 2 * ((m + 2) * d ^ (m + 1)) ≤ d ^ (m + 2) := by
          have h1 : 2 * (m + 2) ≤ d := by omega
          have h2 : 2 * (m + 2) * d ^ (m + 1) ≤ d * d ^ (m + 1) :=
            Nat.mul_le_mul_right (d ^ (m + 1)) h1
          have h3 : d * d ^ (m + 1) = d ^ (m + 2) := by
            rw [Nat.mul_comm]; rfl
          rw [Nat.mul_assoc] at h2
          omega
        have hpow_half : d ^ (m + 2) ≤ 2 * (d - 1) ^ (m + 2) := by omega
        have h2m : 2 ^ m = 2 ^ (m - 1) * 2 := by
          have hstep : 2 ^ ((m - 1) + 1) = 2 ^ (m - 1) * 2 := Nat.pow_succ 2 (m - 1)
          have hm1 : m - 1 + 1 = m := by omega
          rw [hm1] at hstep
          exact hstep
        have hsec : (m + 1) * d ^ (m + 2) ≤ 2 ^ m * (d - 1) ^ (m + 2) := by
          have h1 : (m + 1) * d ^ (m + 2) ≤ 2 ^ (m - 1) * d ^ (m + 2) :=
            Nat.mul_le_mul_right (d ^ (m + 2)) hdom2
          have h2 : 2 ^ (m - 1) * d ^ (m + 2) ≤ 2 ^ (m - 1) * (2 * (d - 1) ^ (m + 2)) :=
            Nat.mul_le_mul_left (2 ^ (m - 1)) hpow_half
          rw [← Nat.mul_assoc, ← h2m] at h2
          exact Nat.le_trans h1 h2
        rw [Nat.mul_add]
        omega
