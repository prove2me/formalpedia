-- Prove2me | Theorems.hex_34.hex_e3.Thm_BookProof_ChapterFreeFieldBornFiberStabilizer_posSupport_bornMap
-- name    : BookProof.ChapterFreeFieldBornFiberStabilizer.posSupport_bornMap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:30:57.682759+00:00
-- url     : https://prove2.me/theorems/34e3b46c-eeb9-4382-a895-ae9e105a4759
-- title:
--   `BookProof.ChapterFreeFieldBornFiberStabilizer.posSupport_bornMap` (x : EuclideanSpace ℝ (Fin n)) : posSupport (bornMap x) = Finset.univ.filter (fun k => x k ≠ 0)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornFiberStabilizer`.
--
--   `BookProof.ChapterFreeFieldBornFiberStabilizer.posSupport_bornMap` (x : EuclideanSpace ℝ (Fin n)) : posSupport (bornMap x) = Finset.univ.filter (fun k => x k ≠ 0)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornFiberStabilizer.posSupport_bornMap`.

-- Generated from ChapterFreeFieldBornFiberStabilizer.lean — theorem BookProof.ChapterFreeFieldBornFiberStabilizer.posSupport_bornMap
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_e5.hex_ba.Def_ChapterFreeFieldBornQuotient
import Definitions.hex_3c.hex_9f.Def_ChapterFreeFieldBornSignGauge
import Definitions.hex_da.hex_56.Def_ChapterFreeFieldBornFiberCardGeneral
import Definitions.hex_ac.hex_51.Def_ChapterFreeFieldBornFiberBounds
import Mathlib
import Definitions.hex_60.hex_5d.Def_ChapterFreeFieldBornFiberStabilizer
open BookProof.ChapterFreeFieldBornFiberStabilizer


open MeasureTheory
open BookProof.ChapterFreeFieldBorn
open BookProof.ChapterFreeFieldBornQuotient
open BookProof.ChapterFreeFieldBornSignGauge
open BookProof.ChapterFreeFieldBornFiberCardGeneral
open BookProof.ChapterFreeFieldBornFiberBounds


variable {n : ℕ}

theorem BookProof.ChapterFreeFieldBornFiberStabilizer.posSupport_bornMap (x : EuclideanSpace ℝ (Fin n)) :
    posSupport (bornMap x) = Finset.univ.filter (fun k => x k ≠ 0) := by sorry
