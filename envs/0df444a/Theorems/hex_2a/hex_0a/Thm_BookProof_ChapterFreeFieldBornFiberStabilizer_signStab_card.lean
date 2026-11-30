-- Prove2me | Theorems.hex_2a.hex_0a.Thm_BookProof_ChapterFreeFieldBornFiberStabilizer_signStab_card
-- name    : BookProof.ChapterFreeFieldBornFiberStabilizer.signStab_card
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:31:05.7656+00:00
-- url     : https://prove2.me/theorems/2a0a2918-1fc5-4b5b-bc33-babf9c453441
-- title:
--   `BookProof.ChapterFreeFieldBornFiberStabilizer.signStab_card` (x : EuclideanSpace ℝ (Fin n)) : (signStab x).card = 2 ^ (Finset.univ.filter (fun k => x k = 0)).card
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornFiberStabilizer`.
--
--   `BookProof.ChapterFreeFieldBornFiberStabilizer.signStab_card` (x : EuclideanSpace ℝ (Fin n)) : (signStab x).card = 2 ^ (Finset.univ.filter (fun k => x k = 0)).card
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornFiberStabilizer.signStab_card`.

-- Generated from ChapterFreeFieldBornFiberStabilizer.lean — theorem BookProof.ChapterFreeFieldBornFiberStabilizer.signStab_card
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

theorem BookProof.ChapterFreeFieldBornFiberStabilizer.signStab_card (x : EuclideanSpace ℝ (Fin n)) :
    (signStab x).card = 2 ^ (Finset.univ.filter (fun k => x k = 0)).card := by sorry
