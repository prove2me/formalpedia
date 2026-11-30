-- Prove2me | Theorems.hex_2a.hex_fa.Thm_BookProof_ChapterCoherentThermalFidelity_coherentThermalFidelity_vacuum_eq_fidelityC
-- name    : BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_vacuum_eq_fidelityC
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:13:58.884437+00:00
-- url     : https://prove2.me/theorems/2afa6117-b253-4903-8dea-f577d5454cf8
-- title:
--   `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_vacuum_eq_fidelityC` {n : ℕ} (q k : EuclideanSpace ℂ (Fin n)) : coherentThermalFidelity 0 (‖q - k‖ ^ 2) = fidelity
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentThermalFidelity`.
--
--   `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_vacuum_eq_fidelityC` {n : ℕ} (q k : EuclideanSpace ℂ (Fin n)) : coherentThermalFidelity 0 (‖q - k‖ ^ 2) = fidelityC q k
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_vacuum_eq_fidelityC`.

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_vacuum_eq_fidelityC
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
import Definitions.hex_85.hex_58.Def_ChapterDisplacedThermalOverlap
import Mathlib
import Definitions.hex_3d.hex_9b.Def_ChapterCoherentThermalFidelity
open BookProof.ChapterCoherentThermalFidelity


noncomputable section


open BookProof.ChapterCoherentOccupation BookProof.ChapterCoherentTemperature
open BookProof.ChapterCoherentFidelity BookProof.ChapterDisplacedThermalOverlap
open Real

variable {nbar lam : ℝ}

theorem BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_vacuum_eq_fidelityC {n : ℕ}
    (q k : EuclideanSpace ℂ (Fin n)) :
    coherentThermalFidelity 0 (‖q - k‖ ^ 2) = fidelityC q k := by sorry
