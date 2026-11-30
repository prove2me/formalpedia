-- Prove2me | solution 1 for BookProof.ChapterFreeFieldBornSignAction.bornMap_boolFlip
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-05T11:17:12.150082+00:00
-- url     : https://prove2.me/submissions/0c0ba20f-8f3e-4f64-812a-b34588203cb1

-- Generated from ChapterFreeFieldBornSignAction.lean — solution of BookProof.ChapterFreeFieldBornSignAction.bornMap_boolFlip
import Mathlib
import Definitions.hex_d0.hex_a1.Def_ChapterFreeFieldBornSignAction
import Theorems.hex_98.hex_17.Thm_BookProof_ChapterFreeFieldBornSignAction_flipVec_pm
import Theorems.hex_6b.hex_4c.Thm_BookProof_ChapterFreeFieldBornSignGauge_bornMap_signFlip
open BookProof.ChapterFreeFieldBornSignAction



open MeasureTheory
open BookProof.ChapterFreeFieldBorn
open BookProof.ChapterFreeFieldBornSignGauge


variable {n : ℕ}

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (b : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    bornMap (boolFlip b x) = bornMap x := bornMap_signFlip (flipVec_pm b) x
