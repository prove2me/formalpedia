-- Prove2me | solution 1 for N4Code.choose_product_inequality_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:51.067801+00:00
-- url     : https://prove2.me/submissions/a2cbf08a-84bd-43cf-80d0-d35525031c4b

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_c5.hex_27.Thm_N4Code_choose_ratio_step
import Theorems.hex_79.hex_80.Thm_N4Code_choose_ratio_telescope
import Theorems.hex_d2.hex_ed.Thm_N4Code_prod_gt_prod_pos
import Theorems.hex_75.hex_da.Thm_N4Code_cast_half_sub

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n1 n2 a b c d : ℕ)
    (hpar : Even n1 ↔ Even n2) (hlt : n1 > n2) (hac : a > c)
    (hbd : d = b + (a - c)) (hcb : c = b + (n1 - n2) / 2)
    (ha1 : a ≤ n1) (hc1 : c ≤ n1) (hb2 : b ≤ n2) (hd2 : d ≤ n2)
    (hbq : (n2 : ℚ) / 2 ≤ b) :
    Nat.choose n1 a * Nat.choose n2 b > Nat.choose n1 c * Nat.choose n2 d := by
  let Δ : ℕ := a - c
  have hΔpos : 0 < Δ := Nat.sub_pos_of_lt hac
  have hΔ : a = c + Δ := by
    simpa [Δ] using (Nat.add_sub_cancel' (le_of_lt hac)).symm
  have hd : d = b + Δ := by
    simpa [Δ] using hbd
  let r1 : ℕ → ℚ := fun j => ((n1 : ℚ) - (c + j : ℚ)) / ((c + j : ℚ) + 1)
  let r2 : ℕ → ℚ := fun j => ((n2 : ℚ) - (b + j : ℚ)) / ((b + j : ℚ) + 1)
  have hc1Δ : c + Δ ≤ n1 := by simpa [hΔ] using ha1
  have hb2Δ : b + Δ ≤ n2 := by simpa [hd] using hd2
  have ht1 : (∏ j ∈ Finset.range Δ, ((Nat.choose n1 (c + j + 1) : ℚ) / Nat.choose n1 (c + j))) =
      (Nat.choose n1 (c + Δ) : ℚ) / Nat.choose n1 c := choose_ratio_telescope n1 c Δ hc1Δ
  have ht2 : (∏ j ∈ Finset.range Δ, ((Nat.choose n2 (b + j + 1) : ℚ) / Nat.choose n2 (b + j))) =
      (Nat.choose n2 (b + Δ) : ℚ) / Nat.choose n2 b := choose_ratio_telescope n2 b Δ hb2Δ
  have hprod1 : (∏ j ∈ Finset.range Δ, ((Nat.choose n1 (c + j + 1) : ℚ) / Nat.choose n1 (c + j))) =
      ∏ j ∈ Finset.range Δ, r1 j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hcj : c + j < n1 := lt_of_lt_of_le (Nat.add_lt_add_left (Finset.mem_range.mp hj) c) hc1Δ
    rw [choose_ratio_step n1 (c + j) hcj]
    simp [r1]
  have hprod2 : (∏ j ∈ Finset.range Δ, ((Nat.choose n2 (b + j + 1) : ℚ) / Nat.choose n2 (b + j))) =
      ∏ j ∈ Finset.range Δ, r2 j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hbj : b + j < n2 := lt_of_lt_of_le (Nat.add_lt_add_left (Finset.mem_range.mp hj) b) hb2Δ
    rw [choose_ratio_step n2 (b + j) hbj]
    simp [r2]
  have hδ : (((n1 - n2) / 2 : ℕ) : ℚ) = ((n1 : ℚ) - n2) / 2 := cast_half_sub n1 n2 (le_of_lt hlt) hpar
  have hδq : 0 < (((n1 - n2) / 2 : ℕ) : ℚ) := by
    have hpos : 0 < n1 - n2 := Nat.sub_pos_of_lt hlt
    have hdiv : 0 < (n1 - n2) / 2 := by
      have hev : Even (n1 - n2) := by
        by_cases h1 : Even n1
        · have h2 : Even n2 := hpar.mp h1
          rcases h1 with ⟨a', ha'⟩
          rcases h2 with ⟨b', hb'⟩
          refine ⟨a' - b', ?_⟩
          rw [ha', hb']
          omega
        · have ho2 : Odd n2 := Nat.not_even_iff_odd.mp (fun h => h1 (hpar.mpr h))
          rcases (Nat.not_even_iff_odd.mp h1) with ⟨a', ha'⟩
          rcases ho2 with ⟨b', hb'⟩
          refine ⟨a' - b', ?_⟩
          rw [ha', hb']
          omega
      rcases hev with ⟨k, hk⟩
      have hkpos : 0 < k := by omega
      rw [hk, ← two_mul k, Nat.mul_div_right k (by decide : 0 < 2)]
      exact hkpos
    exact_mod_cast hdiv
  have hcbq : (c : ℚ) = (b : ℚ) + (((n1 - n2) / 2 : ℕ) : ℚ) := by
    rw [hcb]
    norm_num
  have hcmp : ∀ j, j < Δ → 0 < r2 j ∧ r2 j < r1 j := by
    intro j hj
    let A2 : ℚ := (n2 : ℚ) - (b + j : ℚ)
    let D2 : ℚ := (b + j : ℚ) + 1
    let δ : ℚ := (((n1 - n2) / 2 : ℕ) : ℚ)
    have hD2gtA2 : A2 < D2 := by
      dsimp [A2, D2]
      have h2b : (n2 : ℚ) ≤ 2 * (b : ℚ) := by nlinarith [hbq]
      have hj0 : 0 ≤ (j : ℚ) := by positivity
      nlinarith
    have hstep' : j + 1 ≤ Δ := Nat.succ_le_of_lt hj
    have hle : b + j + 1 ≤ b + Δ := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left hstep' b
    have hbjq : (b + j : ℚ) + 1 ≤ (n2 : ℚ) := by
      exact_mod_cast (le_trans hle hb2Δ)
    have hA2pos : 0 < A2 := by
      dsimp [A2]
      nlinarith [hbjq]
    have hD2p : 0 < D2 := by nlinarith [hA2pos, hD2gtA2]
    have hD2dp : 0 < D2 + δ := by positivity
    have hcross : A2 * (D2 + δ) < (A2 + δ) * D2 := by
      have hmul : δ * A2 < δ * D2 := mul_lt_mul_of_pos_left hD2gtA2 hδq
      nlinarith
    have hstep : A2 / D2 < (A2 + δ) / (D2 + δ) := by
      field_simp [hD2p.ne', hD2dp.ne']
      nlinarith [hcross]
    have hA1 : (n1 : ℚ) - (c + j : ℚ) = A2 + δ := by
      rw [hcbq]
      nlinarith [hδ]
    have hD1 : (c + j : ℚ) + 1 = D2 + δ := by
      rw [hcbq]
      nlinarith [hδ]
    constructor
    · rw [show r2 j = A2 / D2 by simp [r2, A2, D2]]
      exact div_pos hA2pos hD2p
    · rw [show r2 j = A2 / D2 by simp [r2, A2, D2]]
      rw [show r1 j = (A2 + δ) / (D2 + δ) by
        change ((n1 : ℚ) - (c + j : ℚ)) / ((c + j : ℚ) + 1) = (A2 + δ) / (D2 + δ)
        rw [hA1, hD1]]
      exact hstep
  have hprod := prod_gt_prod_pos Δ r1 r2 hΔpos hcmp
  have hratio : (Nat.choose n1 a : ℚ) / Nat.choose n1 c >
      (Nat.choose n2 d : ℚ) / Nat.choose n2 b := by
    calc
      (Nat.choose n1 a : ℚ) / Nat.choose n1 c
          = (Nat.choose n1 (c + Δ) : ℚ) / Nat.choose n1 c := by rw [hΔ]
      _ = ∏ j ∈ Finset.range Δ, r1 j := by
            rw [← ht1, hprod1]
      _ > ∏ j ∈ Finset.range Δ, r2 j := hprod
      _ = (Nat.choose n2 (b + Δ) : ℚ) / Nat.choose n2 b := by
            rw [← ht2, hprod2]
      _ = (Nat.choose n2 d : ℚ) / Nat.choose n2 b := by rw [hd]
  have hC1 : 0 < Nat.choose n1 c := Nat.choose_pos hc1
  have hC2 : 0 < Nat.choose n2 b := Nat.choose_pos hb2
  have hQ : (Nat.choose n1 a : ℚ) * (Nat.choose n2 b : ℚ) >
      (Nat.choose n1 c : ℚ) * (Nat.choose n2 d : ℚ) := by
    have hC1q : (Nat.choose n1 c : ℚ) ≠ 0 := by exact_mod_cast hC1.ne'
    have hC2q : (Nat.choose n2 b : ℚ) ≠ 0 := by exact_mod_cast hC2.ne'
    have h1 := hratio
    field_simp [hC1q, hC2q] at h1
    nlinarith
  exact_mod_cast hQ
end N4Code
