-- Prove2me | solution 1 for TwoAdicNegacyclicSubPyramidCore.thm3_subpyramid_window_and_carry_free_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:58:01.723385+00:00
-- url     : https://prove2.me/submissions/1ce7583c-e7f6-43a2-97e6-4a341d244a81

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem solution (h q : Nat) (hh : 1 ≤ h) :
    let g := Nat.gcd (q + 1) h
    let a0 := (q + 1) / h
    let r0 := (q + 1) % h
    (g ∣ r0) ∧
    (∀ w : Nat, w < g → r0 + w < h) ∧
    (∀ w : Nat, w < g →
      (q * (h + 1) + 1 + w) / h = q + a0 ∧
      (q * (h + 1) + 1 + w) % h = r0 + w) ∧
    (0 < r0 → ∀ w : Nat, 1 ≤ w → w ≤ g →
      (q * (h + 1) + 1 - w) / h = q + a0 ∧
      (q * (h + 1) + 1 - w) % h = r0 - w) ∧
    (r0 = 0 → ∀ w : Nat, 1 ≤ w → w ≤ g →
      (q * (h + 1) + 1 - w) / h = q + a0 - 1 ∧
      (q * (h + 1) + 1 - w) % h = h - w) := by
  intro g a0 r0
  have hh_pos : 0 < h := by omega
  have hg_dvd_q : g ∣ (q + 1) := Nat.gcd_dvd_left (q + 1) h
  have hg_dvd_h : g ∣ h := Nat.gcd_dvd_right (q + 1) h
  have hdivmod : h * a0 + r0 = q + 1 := Nat.div_add_mod (q + 1) h
  have hr0_lt : r0 < h := Nat.mod_lt (q + 1) hh_pos
  have hg_dvd_r0 : g ∣ r0 := by
    have h1 : g ∣ (h * a0) := Nat.dvd_trans hg_dvd_h (Nat.dvd_mul_right h a0)
    have h2 : g ∣ (h * a0 + r0) := by rw [hdivmod]; exact hg_dvd_q
    exact (Nat.dvd_add_right h1).1 h2
  have hg_le_h_sub_r0 : g ≤ h - r0 := by
    have hdvd_diff : g ∣ (h - r0) := Nat.dvd_sub hg_dvd_h hg_dvd_r0
    exact Nat.le_of_dvd (by omega) hdvd_diff
  have hN0_decomp : q * (h + 1) + 1 = h * (q + a0) + r0 := by
    calc
      q * (h + 1) + 1 = q * h + (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = h * q + (h * a0 + r0) := by rw [Nat.mul_comm q h, ← hdivmod]
      _ = h * (q + a0) + r0 := by rw [Nat.mul_add]; omega
  refine ⟨hg_dvd_r0, ?_, ?_, ?_, ?_⟩
  · intro w hw
    omega
  · intro w hw
    have hrem_lt : r0 + w < h := by omega
    have htot : q * (h + 1) + 1 + w = h * (q + a0) + (r0 + w) := by omega
    rw [htot]
    have hdiv : (h * (q + a0) + (r0 + w)) / h = q + a0 := by
      rw [Nat.mul_add_div hh_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hmod : (h * (q + a0) + (r0 + w)) % h = r0 + w := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    exact ⟨hdiv, hmod⟩
  · intro hr0_pos w hw1 hwg
    have hg_le_r0 : g ≤ r0 := Nat.le_of_dvd hr0_pos hg_dvd_r0
    have hrem_lt : r0 - w < h := by omega
    have htot : q * (h + 1) + 1 - w = h * (q + a0) + (r0 - w) := by omega
    rw [htot]
    have hdiv : (h * (q + a0) + (r0 - w)) / h = q + a0 := by
      rw [Nat.mul_add_div hh_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hmod : (h * (q + a0) + (r0 - w)) % h = r0 - w := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    exact ⟨hdiv, hmod⟩
  · intro hr0_zero w hw1 hwg
    have ha0_pos : 1 ≤ a0 := by
      have hmul0 : h * a0 = q + 1 := by omega
      cases h_a : a0 with
      | zero => rw [h_a, Nat.mul_zero] at hmul0; omega
      | succ _ => omega
    have hg_le_h : g ≤ h := Nat.le_of_dvd hh_pos hg_dvd_h
    have hrem_lt : h - w < h := by omega
    have hqa_pos : 1 ≤ q + a0 := by omega
    have htot : q * (h + 1) + 1 - w = h * (q + a0 - 1) + (h - w) := by
      have h1 : h * (q + a0) = h * (q + a0 - 1) + h := by
        calc
          h * (q + a0) = h * ((q + a0 - 1) + 1) := by rw [Nat.sub_add_cancel hqa_pos]
          _ = h * (q + a0 - 1) + h := by rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [htot]
    have hdiv : (h * (q + a0 - 1) + (h - w)) / h = q + a0 - 1 := by
      rw [Nat.mul_add_div hh_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hmod : (h * (q + a0 - 1) + (h - w)) % h = h - w := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    exact ⟨hdiv, hmod⟩
