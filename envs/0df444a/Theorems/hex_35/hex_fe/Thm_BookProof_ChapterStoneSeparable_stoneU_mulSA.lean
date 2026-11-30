-- Prove2me | Theorems.hex_35.hex_fe.Thm_BookProof_ChapterStoneSeparable_stoneU_mulSA
-- name    : BookProof.ChapterStoneSeparable.stoneU_mulSA
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-20T05:01:31.106918+00:00
-- url     : https://prove2.me/theorems/35fe22d7-7c14-49b9-a44f-db95d3f8e958
-- title:
--   `BookProof.ChapterStoneSeparable.stoneU_mulSA` (f : ℤ → ℝ) (t : ℝ) (psi : L2Z) : (mulSA f).stoneU t psi = phaseUnitary f (-t) psi
-- statement:
--   Prove the following Lean 4 theorem from `ChapterStoneSeparable`.
--
--   `BookProof.ChapterStoneSeparable.stoneU_mulSA` (f : ℤ → ℝ) (t : ℝ) (psi : L2Z) : (mulSA f).stoneU t psi = phaseUnitary f (-t) psi
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterStoneSeparable.stoneU_mulSA`.

-- Generated from ChapterStoneSeparable.lean — theorem BookProof.ChapterStoneSeparable.stoneU_mulSA
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
import Mathlib
import Definitions.hex_9f.hex_0e.Def_ChapterStoneSeparable
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
import Definitions.hex_91.hex_58.Def_ChapterUnboundedPosition
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.ChapterUnboundedPosition
open BookProof.ChapterStoneSeparable


open scoped InnerProductSpace
open Filter Topology


open BookProof.ChapterStoneResolvent BookProof.ChapterStoneMeasurable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

theorem BookProof.ChapterStoneSeparable.stoneU_mulSA (f : ℤ → ℝ) (t : ℝ) (psi : L2Z) :
    (mulSA f).stoneU t psi = phaseUnitary f (-t) psi := by sorry
