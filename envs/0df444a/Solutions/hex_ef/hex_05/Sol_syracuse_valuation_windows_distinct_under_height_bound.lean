-- Prove2me | solution 1 for syracuse_valuation_windows_distinct_under_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:12:51.771713+00:00
-- url     : https://prove2.me/submissions/cee5a7b2-07d4-44a0-a283-586eac72cc11

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Positivity
import Theorems.hex_97.hex_b3.Thm_syracuse_valuation_prefix_residue

set_option autoImplicit false

open scoped BigOperators

private theorem affineStep (x : ℕ) :
    2 ^ (3 * x + 1).factorization 2 * syracuseStep x = 3 * x + 1 :=
  Nat.ordProj_mul_ordCompl_eq_self (3 * x + 1) 2

private theorem stepOdd (x : ℕ) : Odd (syracuseStep x) :=
  Nat.not_even_iff_odd.mp fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3 * x + 1 ≠ 0) h.two_dvd

private theorem twoDvdOfOdd {x : ℕ} (hx : Odd x) : 2 ∣ 3 * x + 1 := by
  obtain ⟨r, hr⟩ := hx
  exact ⟨3 * r + 2, by omega⟩

private theorem valPos {x : ℕ} (hx : Odd x) : 1 ≤ (3 * x + 1).factorization 2 :=
  (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp (twoDvdOfOdd hx)

private theorem iterateOdd (y : ℕ) (hy : Odd y) (i : ℕ) :
    Odd (syracuseStep^[i] y) := by
  cases i with
  | zero => simpa using hy
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact stepOdd _

private theorem heightGrowth (y : ℕ) (hy : Odd y) (i : ℕ) :
    2 ^ i * (syracuseStep^[i] y + 1) ≤ 3 ^ i * (y + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let x := syracuseStep^[i] y
    have hpow : 2 ≤ 2 ^ (3 * x + 1).factorization 2 := by
      simpa using Nat.pow_le_pow_right Nat.zero_lt_two (valPos (iterateOdd y hy i))
    have hstep : 2 * (syracuseStep x + 1) ≤ 3 * (x + 1) := by
      have h := Nat.mul_le_mul_right (syracuseStep x) hpow
      rw [affineStep] at h
      omega
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    calc
      (2 ^ i * 2) * (syracuseStep x + 1) =
          2 ^ i * (2 * (syracuseStep x + 1)) := mul_assoc _ _ _
      _ ≤ 2 ^ i * (3 * (x + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 3 * (2 ^ i * (x + 1)) := by ac_rfl
      _ ≤ 3 * (3 ^ i * (y + 1)) := Nat.mul_le_mul_left _ ih
      _ = (3 ^ i * 3) * (y + 1) := by ac_rfl

private theorem heightLt (y m k i : ℕ) (hy : Odd y) (hi : i ≤ m)
    (hsize : 3 ^ m * (y + 1) ≤ 2 ^ (m + k)) :
    syracuseStep^[i] y < 2 ^ k := by
  have hsmaller : 3 ^ i * (y + 1) ≤ 2 ^ (i + k) := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (m - i)) _ (by positivity)
    calc
      3 ^ i * (y + 1) * 2 ^ (m - i) ≤ 3 ^ i * (y + 1) * 3 ^ (m - i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ m * (y + 1) := by rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hi]
      _ ≤ 2 ^ (m + k) := hsize
      _ = 2 ^ (i + k) * 2 ^ (m - i) := by rw [← pow_add]; congr 1; omega
  have h := (heightGrowth y hy i).trans hsmaller
  rw [pow_add] at h
  have := Nat.le_of_mul_le_mul_left h (by positivity)
  omega

theorem solution (y m k : ℕ) (hy : Odd y)
    (hsize : 3 ^ m * (y + 1) ≤ 2 ^ (m + k))
    (hinj : Set.InjOn (fun i : ℕ => syracuseStep^[i] y) {i | i ≤ m}) :
    Set.InjOn (fun i : ℕ => fun j : Fin k =>
      (3 * syracuseStep^[i + j.val] y + 1).factorization 2) {i | i ≤ m} := by
  intro i hi j hj hw
  let x₁ : ℕ → ℕ := fun t => syracuseStep^[i + t] y
  let x₂ : ℕ → ℕ := fun t => syracuseStep^[j + t] y
  let a : ℕ → ℕ := fun t => (3 * x₁ t + 1).factorization 2
  let K := ∑ t ∈ Finset.range k, a t
  have hK : k ≤ K := by
    calc
      k = ∑ _t ∈ Finset.range k, 1 := by simp
      _ ≤ K := Finset.sum_le_sum fun t _ => valPos (iterateOdd y hy (i + t))
  have chain₁ (t : ℕ) (_ : t < k) : 2 ^ a t * x₁ (t + 1) = 3 * x₁ t + 1 := by
    change 2 ^ a t * syracuseStep^[i + (t + 1)] y = 3 * x₁ t + 1
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact affineStep _
  have chain₂ (t : ℕ) (ht : t < k) : 2 ^ a t * x₂ (t + 1) = 3 * x₂ t + 1 := by
    have ha : a t = (3 * x₂ t + 1).factorization 2 := congrFun hw ⟨t, ht⟩
    change 2 ^ a t * syracuseStep^[j + (t + 1)] y = 3 * x₂ t + 1
    rw [ha, ← Nat.add_assoc, Function.iterate_succ_apply']
    exact affineStep _
  have hfinal₁ : 2 ^ (K + 1 - K) ∣ 3 * x₁ k + 1 := by
    rw [show K + 1 - K = 1 by omega, pow_one]
    exact twoDvdOfOdd (iterateOdd y hy (i + k))
  have hfinal₂ : 2 ^ (K + 1 - K) ∣ 3 * x₂ k + 1 := by
    rw [show K + 1 - K = 1 by omega, pow_one]
    exact twoDvdOfOdd (iterateOdd y hy (j + k))
  have hc := syracuse_valuation_prefix_residue k (K + 1) a x₁ x₂ chain₁ chain₂
    (Nat.lt_succ_self K) hfinal₁ hfinal₂
  have hpow : 2 ^ k ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hx₁ : x₁ 0 < 2 ^ (K + 1) := by
    simpa [x₁] using (heightLt y m k i hy hi hsize).trans_le hpow
  have hx₂ : x₂ 0 < 2 ^ (K + 1) := by
    simpa [x₂] using (heightLt y m k j hy hj hsize).trans_le hpow
  exact hinj hi hj (by simpa [x₁, x₂] using hc.eq_of_lt_of_lt hx₁ hx₂)
