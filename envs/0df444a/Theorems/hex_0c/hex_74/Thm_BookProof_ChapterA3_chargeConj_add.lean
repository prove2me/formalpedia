-- Prove2me | Theorems.hex_0c.hex_74.Thm_BookProof_ChapterA3_chargeConj_add
-- name    : BookProof.ChapterA3.chargeConj_add
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T17:42:22.61298+00:00
-- url     : https://prove2.me/theorems/0c74a8ce-429e-43ae-b321-e5d58765c949
-- title:
--   `BookProof.ChapterA3.chargeConj_add` (u v : Fin 4 → ℂ) : chargeConj (u + v) = chargeConj u + chargeConj v
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA3b`.
--
--   `BookProof.ChapterA3.chargeConj_add` (u v : Fin 4 → ℂ) : chargeConj (u + v) = chargeConj u + chargeConj v
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA3.chargeConj_add`.

-- Generated from ChapterA3b.lean — theorem BookProof.ChapterA3.chargeConj_add
import Mathlib
import Definitions.hex_c3.hex_e8.Def_ChapterA3b
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterA3


open Matrix
open scoped ComplexConjugate

theorem BookProof.ChapterA3.chargeConj_add (u v : Fin 4 → ℂ) :
    chargeConj (u + v) = chargeConj u + chargeConj v := by sorry
