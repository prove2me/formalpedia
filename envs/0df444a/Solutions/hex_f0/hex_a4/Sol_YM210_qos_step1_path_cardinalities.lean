-- Prove2me | solution 1 for YM210.qos_step1_path_cardinalities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:32:57.782551+00:00
-- url     : https://prove2.me/submissions/29fc3852-8040-4cae-bf4f-65c69eb0f335

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem solution :
    3 + 9 = 12 ∧
    3 * 4 = 12 ∧
    9 * 6 = 54 ∧
    12 + 54 = 66 ∧
    12 * 6 = 72 ∧
    66 + 3 * 2 = 72 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
