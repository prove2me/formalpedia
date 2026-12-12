-- Prove2me | solution 1 for ShiftedSemigroupCore.peak_count_nonneg_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:04:13.408168+00:00
-- url     : https://prove2.me/submissions/94a5c2fe-e143-461b-9341-88ec54cd7408

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_c2.hex_b3.Thm_ShiftedSemigroupCore_geomSpan_identity

open ShiftedSemigroupCore

theorem solution (d : Nat) (hd : 2 ≤ d) : ∀ m : Nat,
    (d - 1) ^ m ≤ (d - 2) * geomSpan d m + 1 := by
  intro m
  induction m with
  | zero => simp [geomSpan]
  | succ m ihm =>
    have hid_m : (d - 1) * geomSpan d m + 1 = d ^ m := geomSpan_identity d (by omega) m
    have hstep : (d - 1) ^ (m + 1) = (d - 1) ^ m * (d - 1) := Nat.pow_succ (d - 1) m
    have hmul_le : (d - 1) ^ m * (d - 1) ≤ ((d - 2) * geomSpan d m + 1) * (d - 1) :=
      Nat.mul_le_mul_right (d - 1) ihm
    have hrhs : (d - 2) * geomSpan d (m + 1) + 1 =
                ((d - 2) * geomSpan d m + 1) * (d - 1) + (d - 2) * geomSpan d m := by
      simp only [geomSpan]
      rw [Nat.mul_add, ← hid_m, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      have h1 : (d - 2) * ((d - 1) * geomSpan d m) = (d - 2) * geomSpan d m * (d - 1) := by
        rw [Nat.mul_comm (d - 1) (geomSpan d m), Nat.mul_assoc]
      omega
    omega
