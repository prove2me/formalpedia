-- Prove2me | solution 1 for BealCycle12.sign_and_power_reduction_x3r_pm_y6m_zn
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:47:14.876054+00:00
-- url     : https://prove2.me/submissions/e91241b3-bf87-4f07-9fb2-51fbae378f36

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem solution
    (x y z : Int) (r m k p : Nat) (hp_odd : p % 2 = 1) :
    (x ^ (3 * r) + y ^ (6 * m) = z ^ (4 * k) →
      (x ^ r) ^ 3 + (y ^ (2 * m)) ^ 3 = (z ^ k) ^ 4) ∧
    (x ^ (3 * r) - y ^ (6 * m) = z ^ (4 * k) →
      (x ^ r) ^ 3 + (-(y ^ (2 * m))) ^ 3 = (z ^ k) ^ 4) ∧
    (x ^ (3 * r) + y ^ (6 * m) = z ^ (p * k) →
      (x ^ r) ^ 3 + (y ^ (2 * m)) ^ 3 = (z ^ k) ^ p ∧
      (x ^ r) ^ 3 + (y ^ m) ^ 6 = (z ^ k) ^ p) ∧
    (x ^ (3 * r) - y ^ (6 * m) = z ^ (p * k) →
      (x ^ r) ^ 3 + (-(y ^ (2 * m))) ^ 3 = (z ^ k) ^ p ∧
      (-(x ^ r)) ^ 3 + (y ^ m) ^ 6 = (-(z ^ k)) ^ p) := by
  have pow_mul_int : ∀ (a : Int) (u v : Nat), (a ^ v) ^ u = a ^ (u * v) := by
    intro a u v
    rw [← Int.pow_mul, Nat.mul_comm v u]
  have neg_odd_pow : ∀ (a : Int) (q : Nat), q % 2 = 1 → (-a) ^ q = -(a ^ q) := by
    intro a q hq
    have hq_eq : q = 2 * (q / 2) + 1 := by omega
    rw [hq_eq, Int.pow_succ, Int.pow_mul]
    have hsq : (-a) ^ 2 = a ^ 2 := by
      simp [Int.pow_succ, Int.neg_mul_neg]
    rw [hsq, ← Int.pow_mul, Int.pow_succ, Int.mul_neg]
  have hy3 : (y ^ (2 * m)) ^ 3 = y ^ (6 * m) := by
    rw [pow_mul_int y 3 (2 * m)]
    congr 1; omega
  have hx : (x ^ r) ^ 3 = x ^ (3 * r) := pow_mul_int x 3 r
  have hy6 : (y ^ m) ^ 6 = y ^ (6 * m) := pow_mul_int y 6 m
  have hz4 : (z ^ k) ^ 4 = z ^ (4 * k) := pow_mul_int z 4 k
  have hzp : (z ^ k) ^ p = z ^ (p * k) := pow_mul_int z p k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [hx, hy3, hz4]; exact h
  · intro h
    rw [neg_odd_pow (y ^ (2 * m)) 3 (by decide), hx, hy3, hz4]
    omega
  · intro h
    rw [hx, hy3, hy6, hzp]
    exact ⟨h, h⟩
  · intro h
    rw [neg_odd_pow (y ^ (2 * m)) 3 (by decide),
        neg_odd_pow (x ^ r) 3 (by decide),
        neg_odd_pow (z ^ k) p hp_odd,
        hx, hy3, hy6, hzp]
    constructor <;> omega
