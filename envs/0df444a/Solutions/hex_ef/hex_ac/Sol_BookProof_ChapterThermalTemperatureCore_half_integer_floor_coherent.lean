-- Prove2me | solution 1 for BookProof.ChapterThermalTemperatureCore.half_integer_floor_coherent
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T16:33:55.610635+00:00
-- url     : https://prove2.me/submissions/05280ed3-d240-4f40-9d89-f5ea933fb6cb

-- Generated from ChapterThermalTemperatureCore.lean — solution of BookProof.ChapterThermalTemperatureCore.half_integer_floor_coherent
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
import Theorems.hex_93.hex_6d.Thm_BookProof_ChapterCoherentOccupation_coherentOccupation_energy
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
open BookProof.ChapterThermalTemperatureCore



noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution {lam : ℝ} (h : 0 ≤ lam) :
    1 / 2 ≤ ∑' n : ℕ, ((n : ℝ) + 1 / 2) * coherentOccupation lam n := by

  rw [coherentOccupation_energy]
  linarith
