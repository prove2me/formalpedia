-- Prove2me | solution 1 for PauliWeylQuantumRicci.k4_schur_quartic_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:15:37.184777+00:00
-- url     : https://prove2.me/submissions/9e656d3a-2a98-4e90-bb57-b7c582392032

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_fc.hex_30.Thm_PauliWeylQuantumRicci_k4_schur_quartic_bernstein

open PauliWeylQuantumRicci

theorem solution (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    0 < k4SchurQuartic p q := by
  rw [k4_schur_quartic_bernstein]
  have hs : 0 ≤ q - p := by omega
  have hp2 : 0 ≤ p * p := Int.mul_nonneg hp hp
  have hp3 : 0 ≤ p * p * p := Int.mul_nonneg hp2 hp
  have hp4 : 0 ≤ p * p * p * p := Int.mul_nonneg hp3 hp
  have hs2 : 0 ≤ (q - p) * (q - p) := Int.mul_nonneg hs hs
  have hs3 : 0 ≤ (q - p) * (q - p) * (q - p) := Int.mul_nonneg hs2 hs
  have hs4 : 0 ≤ (q - p) * (q - p) * (q - p) * (q - p) := Int.mul_nonneg hs3 hs
  have t1 : 0 ≤ 105 * ((q - p) * (q - p) * (q - p) * (q - p)) := Int.mul_nonneg (by omega) hs4
  have t2 : 0 ≤ 154 * p * ((q - p) * (q - p) * (q - p)) := Int.mul_nonneg (Int.mul_nonneg (by omega) hp) hs3
  have t3 : 0 ≤ 140 * (p * p) * ((q - p) * (q - p)) := Int.mul_nonneg (Int.mul_nonneg (by omega) hp2) hs2
  have t4 : 0 ≤ 48 * (p * p * p) * (q - p) := Int.mul_nonneg (Int.mul_nonneg (by omega) hp3) hs
  have t5 : 0 ≤ 32 * (p * p * p * p) := Int.mul_nonneg (by omega) hp4
  by_cases hp0 : p = 0
  · subst hp0
    have hq2 : 0 < q * q := Int.mul_pos hq hq
    have hq4 : 0 < q * q * q * q := Int.mul_pos (Int.mul_pos hq2 hq) hq
    have ht1_pos : 0 < 105 * ((q - 0) * (q - 0) * (q - 0) * (q - 0)) := by
      have : (q - 0) * (q - 0) * (q - 0) * (q - 0) = q * q * q * q := by grind
      rw [this]
      exact Int.mul_pos (by omega) hq4
    omega
  · have hp_pos : 0 < p := by omega
    have hp2_pos : 0 < p * p := Int.mul_pos hp_pos hp_pos
    have hp4_pos : 0 < p * p * p * p := Int.mul_pos (Int.mul_pos hp2_pos hp_pos) hp_pos
    have ht5_pos : 0 < 32 * (p * p * p * p) := Int.mul_pos (by omega) hp4_pos
    omega
