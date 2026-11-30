-- Prove2me | Theorems.hex_1e.hex_39.Thm_BookProof_BrstReducedTransfer_mem_physicalStates
-- name    : BookProof.BrstReducedTransfer.mem_physicalStates
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T21:10:03.174414+00:00
-- url     : https://prove2.me/theorems/1e395b39-78d6-4506-a383-8686de1c5cad
-- title:
--   `BookProof.BrstReducedTransfer.mem_physicalStates` {x : H} : x ∈ physicalStates Om ↔ Om x = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterBrstReducedTransfer`.
--
--   `BookProof.BrstReducedTransfer.mem_physicalStates` {x : H} : x ∈ physicalStates Om ↔ Om x = 0
--
--   Formalization note: Lean 4 identifier `BookProof.BrstReducedTransfer.mem_physicalStates`.

-- Generated from ChapterBrstReducedTransfer.lean — theorem BookProof.BrstReducedTransfer.mem_physicalStates
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_e3.hex_b5.Def_ChapterBrstReducedTransfer
open BookProof.BrstReducedTransfer



open BookProof BookProof.ChapterStoneResolvent


variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (Om : H →L[ℂ] H)

theorem BookProof.BrstReducedTransfer.mem_physicalStates {x : H} : x ∈ physicalStates Om ↔ Om x = 0 := by sorry
