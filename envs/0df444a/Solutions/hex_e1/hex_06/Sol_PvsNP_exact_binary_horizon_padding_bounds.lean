-- Prove2me | solution 1 for PvsNP.exact_binary_horizon_padding_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:31:27.400616+00:00
-- url     : https://prove2.me/submissions/b59f0b4a-d0ef-4e32-bf46-ace725ba38ca

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.ExactBinaryHorizonPadding

/-- Number of explicit padding bits used for a supplied binary horizon. -/
def paddingLength (horizon : ℕ) : ℕ :=
  2 ^ ((horizon + 2).log2.sqrt + 1)

theorem horizon_le_clock (horizon length : ℕ)
    (enough : paddingLength horizon ≤ length + 2) :
    horizon ≤ (length + 2) ^ (length + 2).log2 := by
  let bits := (horizon + 2).log2
  let width := bits.sqrt + 1
  have width_log : width ≤ (length + 2).log2 :=
    (Nat.le_log2 (by omega : length + 2 ≠ 0)).mpr enough
  have bits_width : bits + 1 ≤ width * width := Nat.lt_succ_sqrt bits
  have below_power : horizon + 2 < 2 ^ (bits + 1) :=
    (Nat.log2_lt (by omega : horizon + 2 ≠ 0)).mp (Nat.lt_succ_self bits)
  calc
    horizon ≤ 2 ^ (bits + 1) := by omega
    _ ≤ 2 ^ (width * width) := Nat.pow_le_pow_right (by decide) bits_width
    _ = (2 ^ width) ^ width := pow_mul _ _ _
    _ ≤ (length + 2) ^ width := Nat.pow_le_pow_left enough _
    _ ≤ (length + 2) ^ (length + 2).log2 := Nat.pow_le_pow_right (by omega) width_log

theorem padding_le_twice_length (horizon length : ℕ)
    (fits : horizon ≤ (length + 2) ^ (length + 2).log2) :
    paddingLength horizon ≤ 2 * (length + 2) := by
  let width := (length + 2).log2
  have width_pos : 0 < width :=
    (Nat.le_log2 (by omega : length + 2 ≠ 0)).mpr (by omega : 2 ^ 1 ≤ length + 2)
  have below_power : length + 2 < 2 ^ (width + 1) :=
    (Nat.log2_lt (by omega : length + 2 ≠ 0)).mp (Nat.lt_succ_self width)
  have result_lt : horizon < 2 ^ ((width + 1) * width) := by
    rw [pow_mul]
    exact fits.trans_lt (Nat.pow_lt_pow_left below_power (by omega))
  have power_large : 1 < (2 : ℕ) ^ ((width + 1) * width) :=
    Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.mul_pos (by omega) width_pos))
  have horizon_power : horizon + 2 < 2 ^ ((width + 1) * width + 1) := by
    rw [pow_succ]
    omega
  have clock_bits : (horizon + 2).log2 < (width + 1) * (width + 1) :=
    (Nat.log2_lt (by omega : horizon + 2 ≠ 0)).mpr <|
      horizon_power.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have shorter : (horizon + 2).log2.sqrt < width + 1 := by
    by_contra! h
    exact (not_le_of_gt clock_bits) ((Nat.mul_le_mul h h).trans (Nat.sqrt_le _))
  have floor_power : 2 ^ width ≤ length + 2 :=
    (Nat.le_log2 (by omega : length + 2 ≠ 0)).mp le_rfl
  unfold paddingLength
  calc
    _ ≤ 2 ^ (width + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 * 2 ^ width := by rw [pow_succ, Nat.mul_comm]
    _ ≤ 2 * (length + 2) := Nat.mul_le_mul_left 2 floor_power

end PvsNP.ExactBinaryHorizonPadding

theorem solution (horizon length : ℕ) :
    let pad := 2 ^ ((horizon + 2).log2.sqrt + 1)
    let clock := (length + 2) ^ (length + 2).log2
    (pad ≤ length + 2 → horizon ≤ clock) ∧
      (horizon ≤ clock → pad ≤ 2 * (length + 2)) := by
  exact ⟨PvsNP.ExactBinaryHorizonPadding.horizon_le_clock horizon length,
    PvsNP.ExactBinaryHorizonPadding.padding_le_twice_length horizon length⟩
