-- Prove2me | solution 1 for BookProof.ChapterThermalTemperatureCore.norm_lt_one_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-11T10:33:56.895991+00:00
-- url     : https://prove2.me/submissions/3a8c6724-58fd-44a9-9154-0d5c8d9e9715

-- Generated from ChapterThermalTemperatureCore.lean — theorem BookProof.ChapterThermalTemperatureCore.norm_lt_one_of_lt_one
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
open BookProof.ChapterThermalTemperatureCore


noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}
open BookProof.ChapterThermalTemperatureCore

theorem solution(h0 : 0 ≤ r) (h1 : r < 1) : ‖r‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1
