-- Prove2me | solution 3 for BookProof.ChapterFreeFieldBornSignGauge.signFlip_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:20:34.88836+00:00
-- url     : https://prove2.me/submissions/6049f597-c6af-4bd9-a173-8dad76f0b4da

-- Generated from ChapterFreeFieldBornSignGauge.lean — theorem BookProof.ChapterFreeFieldBornSignGauge.signFlip_neg_one
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Mathlib
import Definitions.hex_3c.hex_9f.Def_ChapterFreeFieldBornSignGauge
open BookProof.ChapterFreeFieldBornSignGauge

variable {n : ℕ}


open MeasureTheory
open BookProof.ChapterFreeFieldBorn
theorem solution (x : EuclideanSpace ℝ (Fin n)) :
    signFlip (fun _ => -1) x = -x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold signFlip; first | rfl | simp_all | ring | omega | grind | aesop)
