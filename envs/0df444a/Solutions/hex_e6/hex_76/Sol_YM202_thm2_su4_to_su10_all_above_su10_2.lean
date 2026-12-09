-- Prove2me | solution 2 for YM202.thm2_su4_to_su10_all_above_su10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:22:43.08921+00:00
-- url     : https://prove2.me/submissions/51e0a6dd-abb8-4213-835a-6347a15fe704

import Theorems.hex_a0.hex_1e.Thm_YM202_lt_of_add_witness

open YM202

theorem solution :
    10175 < 10275 ∧ 10275 < 10520 ∧ 10520 < 10685 ∧
    10685 < 11003 ∧ 11003 < 11174 ∧ 11174 < 11604 ∧ 9949 < 9984 := by
  refine ⟨lt_of_add_witness _ _ 99 rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_add_witness _ _ 244 rfl
  · exact lt_of_add_witness _ _ 164 rfl
  · exact lt_of_add_witness _ _ 317 rfl
  · exact lt_of_add_witness _ _ 170 rfl
  · exact lt_of_add_witness _ _ 429 rfl
  · exact lt_of_add_witness _ _ 34 rfl
