-- Prove2me | solution 1 for PiNormality.SmoothDenominators.covering
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:34:24.953879+00:00
-- url     : https://prove2.me/submissions/8ff855a6-27c4-45a2-909a-9033adf4468b

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.SmoothDenominators
theorem solution {S : Finset ℕ} (ha : ∀ i ∈ S, 2 ≤ i) (e : ℕ → ℕ) {K : ℕ} (hK : 0 < K) :
    let q := ∏ i ∈ S, i ^ e i
    let P := ∏ i ∈ S, i
    let L := ∑ i ∈ S, e i
    let m := L/K + 1
    ∃ B : ℕ, 0 < B ∧ B ≤ P ^ K ∧ q ∣ B ^ m ∧ B ^ m ≤ q * P ^ m ∧ 2 ^ L ≤ q := by
  dsimp only
  let L := ∑ i ∈ S, e i
  let m := L / K + 1
  let f (i : ℕ) := e i / m + 1
  have hm : 0 < m := Nat.succ_pos _
  have hf1 (i : ℕ) : e i ≤ f i * m := by
    simpa only [f, Nat.mul_comm m] using (Nat.lt_mul_div_succ (e i) hm).le
  have hf2 (i : ℕ) : f i * m ≤ e i + m := by
    dsimp [f]
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨∏ i ∈ S, i ^ f i, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_pos (fun i hi => pow_pos (by have := ha i hi; omega) _)
  · rw [← Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro i hi
    apply Nat.pow_le_pow_right (by have := ha i hi; omega)
    have he : e i ≤ L := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hlt : e i < K * m := he.trans_lt (Nat.lt_mul_div_succ L hK)
    exact (Nat.div_lt_iff_lt_mul hm).mpr hlt
  · rw [← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    rw [← pow_mul]
    exact Nat.pow_dvd_pow _ (hf1 i)
  · rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i hi
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by have := ha i hi; omega) (hf2 i)
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun i hi => Nat.pow_le_pow_left (ha i hi) _)
