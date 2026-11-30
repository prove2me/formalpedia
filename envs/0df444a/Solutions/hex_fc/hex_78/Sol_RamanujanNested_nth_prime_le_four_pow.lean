-- Prove2me | solution 1 for RamanujanNested.nth_prime_le_four_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:02.766094+00:00
-- url     : https://prove2.me/submissions/3a45445b-119f-4877-af58-30ba622cc84d

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution : ∀ n : ℕ, Nat.nth Nat.Prime n ≤ 4 ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two]
    norm_num
  | succ n ih =>
    have hprime_n : Nat.Prime (Nat.nth Nat.Prime n) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
    have hpos : Nat.nth Nat.Prime n ≠ 0 := hprime_n.pos.ne'
    obtain ⟨q, hq_prime, hq_lt, hq_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime n) hpos
    have hle1 : Nat.nth Nat.Prime n + 1 ≤ q := by omega
    have hcount : Nat.count Nat.Prime (Nat.nth Nat.Prime n + 1) ≤ Nat.count Nat.Prime q :=
      Nat.count_monotone Nat.Prime hle1
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n] at hcount
    have hnth_le : Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime hcount
    rw [Nat.nth_count hq_prime] at hnth_le
    calc Nat.nth Nat.Prime (n + 1) ≤ q := hnth_le
      _ ≤ 2 * Nat.nth Nat.Prime n := hq_le
      _ ≤ 2 * 4 ^ (n + 1) := by nlinarith [ih]
      _ ≤ 4 ^ (n + 2) := by
            have h4 : (4 : ℕ) ^ (n + 2) = 4 ^ (n + 1) * 4 := pow_succ 4 (n + 1)
            nlinarith [h4]
end RamanujanNested
