-- Prove2me | Theorems.hex_41.hex_2a.Thm_BookProof_ChapterBoseEinstein_boseEinstein_pos
-- name    : BookProof.ChapterBoseEinstein.boseEinstein_pos
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T21:06:32.772386+00:00
-- url     : https://prove2.me/theorems/412a68cf-1867-4151-92ed-1fcd91f2b1a7
-- title:
--   `BookProof.ChapterBoseEinstein.boseEinstein_pos` (hx : 0 < x) : 0 < boseEinstein x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterBoseEinstein`.
--
--   `BookProof.ChapterBoseEinstein.boseEinstein_pos` (hx : 0 < x) : 0 < boseEinstein x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterBoseEinstein.boseEinstein_pos`.

-- Generated from ChapterBoseEinstein.lean — theorem BookProof.ChapterBoseEinstein.boseEinstein_pos
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Mathlib
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
open BookProof.ChapterBoseEinstein


noncomputable section

open Filter Topology


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation

variable {x : ℝ}

theorem BookProof.ChapterBoseEinstein.boseEinstein_pos (hx : 0 < x) : 0 < boseEinstein x := by sorry
