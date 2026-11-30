-- Prove2me | Theorems.hex_1f.hex_88.Thm_BookProof_ChapterCoherentThermalFidelity_coherentThermalFidelity_eq
-- name    : BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:12:15.285761+00:00
-- url     : https://prove2.me/theorems/1f8826b7-cfcb-4121-87fc-2cf0c8242f36
-- title:
--   `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq` (h : 0 ≤ nbar) (lam : ℝ) : coherentThermalFidelity nbar lam = Real.exp (-(lam / (nbar + 1))) / (nbar + 1)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentThermalFidelity`.
--
--   `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq` (h : 0 ≤ nbar) (lam : ℝ) : coherentThermalFidelity nbar lam = Real.exp (-(lam / (nbar + 1))) / (nbar + 1)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq`.

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
import Definitions.hex_85.hex_58.Def_ChapterDisplacedThermalOverlap
import Mathlib
import Definitions.hex_3d.hex_9b.Def_ChapterCoherentThermalFidelity
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterCoherentOccupation
open BookProof.ChapterCoherentTemperature
open BookProof.ChapterCoherentThermalFidelity


noncomputable section


open BookProof.ChapterCoherentOccupation BookProof.ChapterCoherentTemperature
open BookProof.ChapterCoherentFidelity BookProof.ChapterDisplacedThermalOverlap
open Real

variable {nbar lam : ℝ}

theorem BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq (h : 0 ≤ nbar) (lam : ℝ) :
    coherentThermalFidelity nbar lam = Real.exp (-(lam / (nbar + 1))) / (nbar + 1) := by sorry
