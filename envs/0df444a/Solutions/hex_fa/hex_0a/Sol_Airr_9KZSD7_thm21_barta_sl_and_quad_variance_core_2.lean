-- Prove2me | solution 2 for Airr_9KZSD7.thm21_barta_sl_and_quad_variance_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.302396+00:00
-- url     : https://prove2.me/submissions/3c48f8ef-5fb8-41e6-97e2-94fafc35452b

import Mathlib
import Definitions.hex_23.hex_f8.Def_Core_9KZSD7

open Airr_9KZSD7
theorem solution :
    Nat.beq (bartaAngNum 3) 4 = true ∧
    Nat.beq (bartaRadNum 3) 6 = true ∧
    Nat.beq (bartaDen 3) 25 = true ∧
    Nat.beq ((1 + 2 - 1) * 1) (bartaAngNum 1) = true ∧
    Nat.beq ((4 + 2 - 1) * 1) (bartaAngNum 4) = true ∧
    Nat.beq ((5 + 2 - 2) * 2) (bartaRadNum 5) = true ∧
    -- Haar (b=0) moments scaled by 24: s2=18, s4=15, E0=E1=6, C4=3, C22=D22=1
    Nat.beq (24 - 18) 6 = true ∧
    Nat.beq (24 + 15 - 2 * 18) 3 = true ∧
    Nat.beq (18 - 15) 3 = true ∧
    -- M_{2,perp}(0) = (C4 - 4 C22 + 2 D22) = (3 - 4 + 2)/24 = 1/24
    Nat.beq (3 + 2 - 4) 1 = true ∧
    -- Sharp V_quad(0) scaled by 48: C22 + |2 C22 - E0 E1| = (2 + (4 - 3))/48 = 3/48 = 1/16
    Nat.beq (2 + (4 - 3)) 3 = true ∧
    Nat.beq (3 * 16) 48 = true ∧
    -- Explicit a = e = (1/sqrt(2), 1/sqrt(2), 0, 0) variance scaled by 192: 3 + 4 + 2 + 3 = 12 = 192/16
    Nat.beq (3 + 4 + 2 + 3) 12 = true ∧
    Nat.beq (12 * 16) 192 = true := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
