-- Prove2me | solution 1 for AirrF39SrgSedentariness.trinomial_case_A_neg1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:31:59.095917+00:00
-- url     : https://prove2.me/submissions/2ccea9cd-66dd-44c7-9dfa-357f9852afda

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G
import Theorems.hex_4b.hex_b4.Thm_AirrF39SrgSedentariness_sq_sum_ge_two_mul

open AirrF39SrgSedentariness

theorem solution (f g : Nat) (hf : f ≥ 1) (hg : g ≥ 1) :
    f * f + g * g = f * g + 1 ↔ f = 1 ∧ g = 1 := by
  refine ⟨fun h => ?_, fun ⟨hf1, hg1⟩ => by rw [hf1, hg1]⟩
  by_cases hf2 : f ≥ 2
  · by_cases hg2 : g ≥ 2
    · have hfg : f * g ≥ 4 := Nat.mul_le_mul hf2 hg2
      have hsq := sq_sum_ge_two_mul f g
      have h2fg : 2 * f * g = f * g + f * g := by rw [Nat.two_mul, Nat.add_mul]
      omega
    · have hg1 : g = 1 := by omega
      rw [hg1, Nat.mul_one] at h
      have hff : f * f ≥ 2 * f := Nat.mul_le_mul_right f hf2
      omega
  · have hf1 : f = 1 := by omega
    rw [hf1, Nat.one_mul] at h
    by_cases hg2 : g ≥ 2
    · have hgg : g * g ≥ 2 * g := Nat.mul_le_mul_right g hg2
      omega
    · exact ⟨hf1, by omega⟩
