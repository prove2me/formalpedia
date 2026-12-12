-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.f3_chromatic_extremal_bound_all_S_ge_7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:54:12.973741+00:00
-- url     : https://prove2.me/submissions/b4b02664-19f9-4560-86a4-3c51b5629d65

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_63.hex_bb.Thm_AlonTarsiOhbaExtremal_four_mul_le_sq_add
import Theorems.hex_ed.hex_dc.Thm_AlonTarsiOhbaExtremal_gap3_suboptimal
import Theorems.hex_84.hex_ef.Thm_AlonTarsiOhbaExtremal_nine_mul_a_le_two_sq
import Theorems.hex_7f.hex_75.Thm_AlonTarsiOhbaExtremal_sq_div9_le_sq_div8_sub1

open AlonTarsiOhbaExtremal

theorem solution (a b c : Nat)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hS : 7 ≤ a + b + c) :
    let S := a + b + c
    let T := (S * S) / 8 - 1
    let d1 := (a * b) / 2 + (a * c) / 2
    let d2 := (a * b) / 2 + (b * c) / 2
    let d3 := (a * c) / 2 + (b * c) / 2
    (a * (b + c) ≤ T ∧ (b * c) / 2 - 1 ≤ T) ∨
    (d1 ≤ T ∧ d2 ≤ T ∧ d3 ≤ T) ∨
    (((a * c) % 2 = 0 ∨ (b * c) % 2 = 0) ∧ d1 ≤ T ∧ d2 ≤ T ∧ d3 - 1 ≤ T) ∨
    ((a * b) % 2 = 0 ∧ (a * c) % 2 = 0 ∧ d1 ≤ T ∧ d2 - 1 ≤ T ∧ d3 - 1 ≤ T) := by
  intro S T d1 d2 d3
  have hd1_le : d1 ≤ T := by
    have hsum : d1 ≤ (a * (b + c)) / 2 := by
      have hmul : a * b + a * c = a * (b + c) := (Nat.mul_add a b c).symm
      omega
    have h9 := nine_mul_a_le_two_sq a b c hab hbc
    have hSsq : (a + b + c) * (a + b + c) = S * S := rfl
    rw [hSsq] at h9
    have h9b : (a * (b + c)) / 2 ≤ (S * S) / 9 := by omega
    exact Nat.le_trans (Nat.le_trans hsum h9b) (sq_div9_le_sq_div8_sub1 S hS)
  have hd3_amgm : d3 ≤ (S * S) / 8 := by
    have hmul : a * c + b * c = (a + b) * c := (Nat.add_mul a b c).symm
    have ham := four_mul_le_sq_add (a + b) c
    have hsum : a + b + c = S := rfl
    rw [hsum] at ham
    omega
  have hd2_amgm : d2 ≤ (S * S) / 8 := by
    have hmul : a * b + b * c = b * (a + c) := by
      rw [Nat.mul_comm a b, ← Nat.mul_add]
    have ham := four_mul_le_sq_add b (a + c)
    have hsum : b + (a + c) = S := by omega
    rw [hsum] at ham
    omega
  cases Nat.decLe d2 T with
  | isTrue hd2_ok =>
    cases Nat.decEq ((a * c) % 2) 0 with
    | isTrue hac0 =>
      right; right; left
      exact ⟨Or.inl hac0, hd1_le, hd2_ok, by omega⟩
    | isFalse hac1 =>
      cases Nat.decEq ((b * c) % 2) 0 with
      | isTrue hbc0 =>
        right; right; left
        exact ⟨Or.inr hbc0, hd1_le, hd2_ok, by omega⟩
      | isFalse hbc1 =>
        right; left
        have hmul : a * c + b * c = (a + b) * c := (Nat.add_mul a b c).symm
        have ham := four_mul_le_sq_add (a + b) c
        have hsum : a + b + c = S := rfl
        rw [hsum] at ham
        have hodd : d3 ≤ T := by omega
        exact ⟨hd1_le, hd2_ok, hodd⟩
  | isFalse hd2_big =>
    have hnotgap3 : ¬ (2 * b + 3 ≤ S) := by
      intro hg
      have hle := gap3_suboptimal S b hg
      have hmul : a * b + b * c = b * (S - b) := by
        have hsub : S - b = a + c := by omega
        rw [hsub, Nat.mul_comm a b, ← Nat.mul_add]
      omega
    have ha_le2 : a ≤ 2 := by omega
    have ha12 : a = 1 ∨ a = 2 := by omega
    cases ha12 with
    | inl ha1 =>
      cases Nat.decEq S 7 with
      | isTrue hS7 =>
        have hb3 : b = 3 := by omega
        have hc3 : c = 3 := by omega
        have hcontr : d2 ≤ T := by
          show (a * b) / 2 + (b * c) / 2 ≤ ((a + b + c) * (a + b + c)) / 8 - 1
          rw [ha1, hb3, hc3]
          decide
        exact absurd hcontr hd2_big
      | isFalse hne7 =>
        left
        have hS8 : 8 ≤ S := by omega
        have hbc_am := four_mul_le_sq_add b c
        have hbc_sum : b + c = S - 1 := by omega
        have hbc_sq : (b + c) * (b + c) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
        have hSsq : 8 * S ≤ S * S := Nat.mul_le_mul_right S hS8
        have hsrc1 : a * (b + c) ≤ T := by
          rw [ha1, Nat.one_mul]
          omega
        have hsrc2 : (b * c) / 2 - 1 ≤ T := by omega
        exact ⟨hsrc1, hsrc2⟩
    | inr ha2 =>
      right; right; right
      have hab0 : (a * b) % 2 = 0 := by rw [ha2]; omega
      have hac0 : (a * c) % 2 = 0 := by rw [ha2]; omega
      exact ⟨hab0, hac0, hd1_le, by omega, by omega⟩
