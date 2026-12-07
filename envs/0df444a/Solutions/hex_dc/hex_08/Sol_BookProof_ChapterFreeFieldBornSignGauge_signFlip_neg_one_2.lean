-- Prove2me | solution 2 for BookProof.ChapterFreeFieldBornSignGauge.signFlip_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:36:25.66439+00:00
-- url     : https://prove2.me/submissions/43ed0fbf-30cf-4334-b53a-c7f7a9c1aec2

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
