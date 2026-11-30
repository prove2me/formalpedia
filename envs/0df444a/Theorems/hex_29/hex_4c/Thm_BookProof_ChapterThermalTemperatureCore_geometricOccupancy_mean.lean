-- Prove2me | Theorems.hex_29.hex_4c.Thm_BookProof_ChapterThermalTemperatureCore_geometricOccupancy_mean
-- name    : BookProof.ChapterThermalTemperatureCore.geometricOccupancy_mean
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:24:23.78937+00:00
-- url     : https://prove2.me/theorems/294c2c2e-11af-4ec7-9bed-35e52eac4629
-- title:
--   `BookProof.ChapterThermalTemperatureCore.geometricOccupancy_mean` (h0 : 0 ≤ r) (h1 : r < 1) : ∑' n : ℕ, (n : ℝ) * geometricOccupancy r n = r / (1 - r)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterThermalTemperatureCore`.
--
--   `BookProof.ChapterThermalTemperatureCore.geometricOccupancy_mean` (h0 : 0 ≤ r) (h1 : r < 1) : ∑' n : ℕ, (n : ℝ) * geometricOccupancy r n = r / (1 - r)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterThermalTemperatureCore.geometricOccupancy_mean`.

-- Generated from ChapterThermalTemperatureCore.lean — theorem BookProof.ChapterThermalTemperatureCore.geometricOccupancy_mean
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

theorem BookProof.ChapterThermalTemperatureCore.geometricOccupancy_mean (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑' n : ℕ, (n : ℝ) * geometricOccupancy r n = r / (1 - r) := by sorry
