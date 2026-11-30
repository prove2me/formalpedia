-- Prove2me | Theorems.hex_40.hex_a7.Thm_BookProof_ChapterThermalTemperatureCore_thermal_temperature_eq_energy_expectation_coth
-- name    : BookProof.ChapterThermalTemperatureCore.thermal_temperature_eq_energy_expectation_coth
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:25:32.643989+00:00
-- url     : https://prove2.me/theorems/40a7b0d3-b835-418e-af4e-0c04cd3f61cc
-- title:
--   `BookProof.ChapterThermalTemperatureCore.thermal_temperature_eq_energy_expectation_coth` {x : ℝ} (hx : 0 < x) : Real.cosh (x / 2) / (2 * Real.sinh (x / 2)) = ∑' n : ℕ, ((n : ℝ) + 1
-- statement:
--   Prove the following Lean 4 theorem from `ChapterThermalTemperatureCore`.
--
--   `BookProof.ChapterThermalTemperatureCore.thermal_temperature_eq_energy_expectation_coth` {x : ℝ} (hx : 0 < x) : Real.cosh (x / 2) / (2 * Real.sinh (x / 2)) = ∑' n : ℕ, ((n : ℝ) + 1 / 2) * thermalProb (boseEinstein x) n
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterThermalTemperatureCore.thermal_temperature_eq_energy_expectation_coth`.

-- Generated from ChapterThermalTemperatureCore.lean — theorem BookProof.ChapterThermalTemperatureCore.thermal_temperature_eq_energy_expectation_coth
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterBoseEinstein
open BookProof.ChapterCoherentTemperature
open BookProof.ChapterThermalTemperatureCore


noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}

theorem BookProof.ChapterThermalTemperatureCore.thermal_temperature_eq_energy_expectation_coth {x : ℝ} (hx : 0 < x) :
    Real.cosh (x / 2) / (2 * Real.sinh (x / 2))
      = ∑' n : ℕ, ((n : ℝ) + 1 / 2) * thermalProb (boseEinstein x) n := by sorry
