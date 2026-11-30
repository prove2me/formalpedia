-- Prove2me | Theorems.hex_22.hex_1f.Thm_BookProof_ChapterSpectralEnergyBound_norm_evolve
-- name    : BookProof.ChapterSpectralEnergyBound.norm_evolve
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:56:26.194564+00:00
-- url     : https://prove2.me/theorems/221f355f-b7c2-4082-964b-54919606b84c
-- title:
--   `BookProof.ChapterSpectralEnergyBound.norm_evolve` (f : n → ℝ) (t : ℝ) (v : EuclideanSpace ℂ n) : ‖evolve f t v‖ = ‖v‖
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSpectralEnergyBound`.
--
--   `BookProof.ChapterSpectralEnergyBound.norm_evolve` (f : n → ℝ) (t : ℝ) (v : EuclideanSpace ℂ n) : ‖evolve f t v‖ = ‖v‖
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSpectralEnergyBound.norm_evolve`.

-- Generated from ChapterSpectralEnergyBound.lean — theorem BookProof.ChapterSpectralEnergyBound.norm_evolve
import Mathlib
import Definitions.hex_48.hex_bb.Def_ChapterSpectralEnergyBound
import Definitions.hex_05.hex_20.Def_ChapterBornMeasure
open BookProof.ChapterBornMeasure
open BookProof.ChapterSpectralEnergyBound



variable {n : Type*} [Fintype n]

theorem BookProof.ChapterSpectralEnergyBound.norm_evolve (f : n → ℝ) (t : ℝ) (v : EuclideanSpace ℂ n) :
    ‖evolve f t v‖ = ‖v‖ := by sorry
