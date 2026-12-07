-- Prove2me | solution 1 for syracuse_nontrivial_period_coordinates_at_6148849664
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:51:11.857229+00:00
-- url     : https://prove2.me/submissions/7d818d54-5583-4cdb-b0c8-77828e752d73

import Theorems.hex_51.hex_12.Thm_syracuse_no_cycle_below_6148849664
import Theorems.hex_a4.hex_65.Thm_syracuse_periodic_reaches_one
import Theorems.hex_b4.hex_1a.Thm_syracuse_cycle_three_consecutive_entries_budget
import Theorems.hex_95.hex_58.Thm_syracuse_cycle_pow_two_gt_pow_three

/-
  Adapted from the accepted Prove2me solution 69c974c0 by user FormallyCorrect for
  syracuse_nontrivial_period_coordinates_at_1241513984 (theorem a093b898); only the cutoff, the
  budget base b and the two Farey generators changed (the lower one is now the mediant
  (111202, 176251), which lies below log2 3). The power-comparison scheme
  (budgetMargin) goes back to the accepted submission for
  syracuse_nontrivial_period_coordinates_at_twenty_million (theorem
  3cab8615-2e85-420a-8a3f-88728e4955e0) by user immiq. Apache-2.0 via the Prove2me terms.
-/

set_option exponentiation.threshold 400000

/- Compare powers by clearing rational exponents. -/
private theorem transposePowers (a i j : ℕ) : (a ^ i) ^ j = (a ^ j) ^ i := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm i j]

private theorem budgetMargin (p K : ℕ) (hp : 0 < p) (hu : 125743 * p ≤ 79335 * K) :
    10592273120227988677119477547009 ^ p < 2 ^ (3 * K) * 392306411805946370654069587968 ^ p := by
  apply Nat.lt_of_not_ge
  intro hbad
  have hfixed : (10592273120227988677119477547009 : ℕ) ^ 79335 < 2 ^ (3 * 125743) * 392306411805946370654069587968 ^ 79335 := by decide +kernel
  have h : ((10592273120227988677119477547009 : ℕ) ^ p) ^ 79335 < (2 ^ (3 * K) * 392306411805946370654069587968 ^ p) ^ 79335 := by
    calc
      ((10592273120227988677119477547009 : ℕ) ^ p) ^ 79335 = (10592273120227988677119477547009 ^ 79335) ^ p := transposePowers _ _ _
      _ < (2 ^ (3 * 125743) * 392306411805946370654069587968 ^ 79335) ^ p :=
        Nat.pow_lt_pow_left (n := p) hfixed (Nat.ne_of_gt hp)
      _ ≤ (2 ^ (3 * K) * 392306411805946370654069587968 ^ p) ^ 79335 := by
        rw [Nat.mul_pow, Nat.mul_pow, transposePowers 392306411805946370654069587968 79335 p]
        apply Nat.mul_le_mul_right
        rw [← Nat.pow_mul, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.not_le_of_gt h (Nat.pow_le_pow_left hbad _)

private theorem meanLower (p K : ℕ) (hp : 0 < p) (hg : 3 ^ p < 2 ^ K) :
    176251 * p < 111202 * K := by
  have hblock : (2 : ℕ) ^ 176251 < 3 ^ 111202 := by decide +kernel
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    (2 : ℕ) ^ (176251 * p) = (2 ^ 176251) ^ p := Nat.pow_mul 2 176251 p
    _ < (3 ^ 111202) ^ p := Nat.pow_lt_pow_left hblock (Nat.ne_of_gt hp)
    _ = (3 ^ p) ^ 111202 := Nat.pow_right_comm 3 111202 p
    _ < (2 ^ K) ^ 111202 := Nat.pow_lt_pow_left hg (by decide)
    _ = 2 ^ (111202 * K) := (Nat.pow_mul' 2 111202 K).symm

theorem solution (m p : ℕ) (hm : 0 < m) (hp : 0 < p)
    (hcycle : syracuseStep^[p] m = m) (hne : m ≠ 1) :
    let K := ∑ i ∈ Finset.range p, (3*syracuseStep^[i] m+1).factorization 2
    190537 ≤ p ∧ (∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      p = 111202*a + 79335*b ∧ K = 176251*a + 125743*b) := by
  intro K
  have hbase (i : ℕ) : 6148849664 ≤ syracuseStep^[i] m := by
    apply Nat.le_of_not_gt
    intro hsmall
    have hpos : 0 < syracuseStep^[i] m := by
      cases i with
      | zero => exact hm
      | succ j =>
        rw [Function.iterate_succ_apply']
        exact Nat.ordCompl_pos 2 (by omega : 3 * syracuseStep^[j] m + 1 ≠ 0)
    have hreturn : syracuseStep^[p] (syracuseStep^[i] m) = syracuseStep^[i] m := by
      rw [← Function.iterate_add_apply, Nat.add_comm p i, Function.iterate_add_apply, hcycle]
    have hone := syracuse_no_cycle_below_6148849664 _ p hpos hp hsmall hreturn
    exact hne (syracuse_periodic_reaches_one m p hp hcycle ⟨i, hone⟩)
  have budget := syracuse_cycle_three_consecutive_entries_budget m p 768606208
    (by decide) hcycle hbase
  have hg : 3 ^ p < 2 ^ K := syracuse_cycle_pow_two_gt_pow_three m p hm hp hcycle
  have exphigh : 79335 * K < 125743 * p := by
    apply Nat.lt_of_not_ge
    intro contra
    exact Nat.not_le_of_gt (budgetMargin p K hp contra) budget
  have explow : 176251 * p < 111202 * K := meanLower p K hp hg
  refine ⟨by omega, 125743 * p - 79335 * K, 111202 * K - 176251 * p, by omega, by omega, by omega, by omega⟩
