-- Prove2me | Theorems.hex_18.hex_dd.Thm_BookProof_ChapterThermalTemperatureCore_half_integer_floor
-- name    : BookProof.ChapterThermalTemperatureCore.half_integer_floor
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:24:31.291988+00:00
-- url     : https://prove2.me/theorems/18dd76d3-8a05-488d-91b9-c8601219ecf8
-- title:
--   `BookProof.ChapterThermalTemperatureCore.half_integer_floor` {nbar : ℝ} (h : 0 ≤ nbar) : 1 / 2 ≤ (∑' n : ℕ, ((n : ℝ) + 1 / 2) * thermalProb nbar n) ∧ ((∑' n : ℕ, ((n : ℝ) + 1 / 2)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterThermalTemperatureCore`.
--
--   `BookProof.ChapterThermalTemperatureCore.half_integer_floor` {nbar : ℝ} (h : 0 ≤ nbar) : 1 / 2 ≤ (∑' n : ℕ, ((n : ℝ) + 1 / 2) * thermalProb nbar n) ∧ ((∑' n : ℕ, ((n : ℝ) + 1 / 2) * thermalProb nbar n) = 1 / 2 ↔ nbar = 0)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterThermalTemperatureCore.half_integer_floor`.

-- Generated from ChapterThermalTemperatureCore.lean — theorem BookProof.ChapterThermalTemperatureCore.half_integer_floor
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterCoherentTemperature
open BookProof.ChapterThermalTemperatureCore


noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}

theorem BookProof.ChapterThermalTemperatureCore.half_integer_floor {nbar : ℝ} (h : 0 ≤ nbar) :
    1 / 2 ≤ (∑' n : ℕ, ((n : ℝ) + 1 / 2) * thermalProb nbar n) ∧
      ((∑' n : ℕ, ((n : ℝ) + 1 / 2) * thermalProb nbar n) = 1 / 2 ↔ nbar = 0) := by sorry
