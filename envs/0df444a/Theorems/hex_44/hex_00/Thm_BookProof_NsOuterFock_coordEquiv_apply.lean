-- Prove2me | Theorems.hex_44.hex_00.Thm_BookProof_NsOuterFock_coordEquiv_apply
-- name    : BookProof.NsOuterFock.coordEquiv_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:27:59.722375+00:00
-- url     : https://prove2.me/theorems/44001dcd-d78f-47f5-a98d-5cd9f8876e37
-- title:
--   `BookProof.NsOuterFock.coordEquiv_apply` {n : ℕ} (p : Fin n) (l : NsLoc) : coordEquiv n (p, l) = coordOf p l
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsOuterFockFarisLavine`.
--
--   `BookProof.NsOuterFock.coordEquiv_apply` {n : ℕ} (p : Fin n) (l : NsLoc) : coordEquiv n (p, l) = coordOf p l
--
--   Formalization note: Lean 4 identifier `BookProof.NsOuterFock.coordEquiv_apply`.

-- Generated from ChapterNsOuterFockFarisLavine.lean — theorem BookProof.NsOuterFock.coordEquiv_apply
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Mathlib
import Definitions.hex_98.hex_73.Def_ChapterNsOuterFockFarisLavine
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa



open Finset MvPolynomial
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL

noncomputable section

theorem BookProof.NsOuterFock.coordEquiv_apply {n : ℕ} (p : Fin n) (l : NsLoc) :
    coordEquiv n (p, l) = coordOf p l := by sorry
