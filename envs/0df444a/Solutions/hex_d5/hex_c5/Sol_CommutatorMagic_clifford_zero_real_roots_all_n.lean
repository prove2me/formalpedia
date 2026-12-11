-- Prove2me | solution 1 for CommutatorMagic.clifford_zero_real_roots_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:36:48.845018+00:00
-- url     : https://prove2.me/submissions/dbf50ff5-25b4-47b2-a7c1-35acf6f17ce5

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A
import Theorems.hex_c8.hex_c2.Thm_CommutatorMagic_int_pow_nonneg
import Theorems.hex_1f.hex_61.Thm_CommutatorMagic_int_pow_pos

open CommutatorMagic

theorem solution (a b p q : Int) (k : Nat)
    (ha : a > 0) (hb : b > 0) (hp : p ≠ 0) :
    let X2 := p * p
    let Q2 := q * q
    let u := X2 - 4 * Q2
    a * (X2 * X2) ^ k + b * (u * u) ^ k > 0 := by
  dsimp only
  have hX2 : p * p > 0 := by
    rcases Int.lt_trichotomy p 0 with hlt | heq | hgt
    · exact Int.mul_pos_of_neg_of_neg hlt hlt
    · exact absurd heq hp
    · exact Int.mul_pos hgt hgt
  have hX4 : (p * p) * (p * p) > 0 := Int.mul_pos hX2 hX2
  have hpow1 : ((p * p) * (p * p)) ^ k > 0 := int_pow_pos hX4 k
  have hu2 : (p * p - 4 * (q * q)) * (p * p - 4 * (q * q)) ≥ 0 := by
    rcases Int.lt_trichotomy (p * p - 4 * (q * q)) 0 with hlt | heq | hgt
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hlt hlt)
    · rw [heq]; decide
    · exact Int.le_of_lt (Int.mul_pos hgt hgt)
  have hpow2 : ((p * p - 4 * (q * q)) * (p * p - 4 * (q * q))) ^ k ≥ 0 := int_pow_nonneg hu2 k
  have term1 : a * ((p * p) * (p * p)) ^ k > 0 := Int.mul_pos ha hpow1
  have term2 : b * ((p * p - 4 * (q * q)) * (p * p - 4 * (q * q))) ^ k ≥ 0 :=
    Int.mul_nonneg (Int.le_of_lt hb) hpow2
  omega
