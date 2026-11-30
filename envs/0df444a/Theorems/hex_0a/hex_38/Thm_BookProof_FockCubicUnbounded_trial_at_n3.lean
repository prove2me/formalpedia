-- Prove2me | Theorems.hex_0a.hex_38.Thm_BookProof_FockCubicUnbounded_trial_at_n3
-- name    : BookProof.FockCubicUnbounded.trial_at_n3
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:34:18.183963+00:00
-- url     : https://prove2.me/theorems/0a38cd1c-dbe8-47a3-bba5-65972c5018cd
-- title:
--   `BookProof.FockCubicUnbounded.trial_at_n3` (k n : ℕ) (c : ℝ) : trial k n c (confAt k (n + 3)) = ((c : ℝ) : ℂ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockCubicUnbounded`.
--
--   `BookProof.FockCubicUnbounded.trial_at_n3` (k n : ℕ) (c : ℝ) : trial k n c (confAt k (n + 3)) = ((c : ℝ) : ℂ)
--
--   Formalization note: Lean 4 identifier `BookProof.FockCubicUnbounded.trial_at_n3`.

-- Generated from ChapterFockCubicUnbounded.lean — theorem BookProof.FockCubicUnbounded.trial_at_n3
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Mathlib
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_ef.hex_6a.Def_ChapterTempleSeparationNecessary
open BookProof.FockSecondQuantization
open BookProof.TempleSeparationNecessary
open BookProof.FockCubicUnbounded


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation

theorem BookProof.FockCubicUnbounded.trial_at_n3 (k n : ℕ) (c : ℝ) :
    trial k n c (confAt k (n + 3)) = ((c : ℝ) : ℂ) := by sorry
