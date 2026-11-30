-- Prove2me | Theorems.hex_0b.hex_6d.Thm_BookProof_ChapterCoherentThermalFidelity_width_unique
-- name    : BookProof.ChapterCoherentThermalFidelity.width_unique
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:13:46.402984+00:00
-- url     : https://prove2.me/theorems/0b6d9cf1-f375-4b8e-8129-d97295c922f3
-- title:
--   `BookProof.ChapterCoherentThermalFidelity.width_unique` (h : 0 ≤ nbar) {w : ℝ} (hw : 0 < w) (hfid : ∀ lam : ℝ, coherentThermalFidelity nbar lam = Real.exp (-(lam / w)) / w) : w = n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentThermalFidelity`.
--
--   `BookProof.ChapterCoherentThermalFidelity.width_unique` (h : 0 ≤ nbar) {w : ℝ} (hw : 0 < w) (hfid : ∀ lam : ℝ, coherentThermalFidelity nbar lam = Real.exp (-(lam / w)) / w) : w = nbar + 1
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentThermalFidelity.width_unique`.

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.width_unique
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

theorem BookProof.ChapterCoherentThermalFidelity.width_unique (h : 0 ≤ nbar) {w : ℝ} (hw : 0 < w)
    (hfid : ∀ lam : ℝ, coherentThermalFidelity nbar lam = Real.exp (-(lam / w)) / w) :
    w = nbar + 1 := by sorry
