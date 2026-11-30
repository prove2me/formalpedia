-- Prove2me | Theorems.hex_3f.hex_fb.Thm_BookProof_ChapterStoneSeparable_eq_stoneU_of_hasDerivAt
-- name    : BookProof.ChapterStoneSeparable.eq_stoneU_of_hasDerivAt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-20T05:01:37.187975+00:00
-- url     : https://prove2.me/theorems/3ffb2bbf-48f7-45d7-aec7-80c4b0e22ddb
-- title:
--   `BookProof.ChapterStoneSeparable.eq_stoneU_of_hasDerivAt` (T : UnboundedSelfAdjoint H) (G : WeakMeasurableUnitaryGroup H) (h : ∀ x : T.domain, HasDerivAt (fun t : ℝ => G.U t (x : H
-- statement:
--   Prove the following Lean 4 theorem from `ChapterStoneSeparable`.
--
--   `BookProof.ChapterStoneSeparable.eq_stoneU_of_hasDerivAt` (T : UnboundedSelfAdjoint H) (G : WeakMeasurableUnitaryGroup H) (h : ∀ x : T.domain, HasDerivAt (fun t : ℝ => G.U t (x : H)) ((-Complex.I) • T.op x) 0) (t : ℝ) : G.U t = T.stoneU t
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterStoneSeparable.eq_stoneU_of_hasDerivAt`.

-- Generated from ChapterStoneSeparable.lean — theorem BookProof.ChapterStoneSeparable.eq_stoneU_of_hasDerivAt
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_9f.hex_0e.Def_ChapterStoneSeparable
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
import Definitions.hex_18.hex_38.Def_ChapterStoneMeasurable
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneSeparable


open scoped InnerProductSpace
open Filter Topology


open BookProof.ChapterStoneResolvent BookProof.ChapterStoneMeasurable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

theorem BookProof.ChapterStoneSeparable.eq_stoneU_of_hasDerivAt (T : UnboundedSelfAdjoint H) (G : WeakMeasurableUnitaryGroup H)
    (h : ∀ x : T.domain, HasDerivAt (fun t : ℝ => G.U t (x : H)) ((-Complex.I) • T.op x) 0)
    (t : ℝ) : G.U t = T.stoneU t := by sorry
