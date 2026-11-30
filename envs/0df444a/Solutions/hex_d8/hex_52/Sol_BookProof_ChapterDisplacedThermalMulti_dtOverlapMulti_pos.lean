-- Prove2me | solution 1 for BookProof.ChapterDisplacedThermalMulti.dtOverlapMulti_pos
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T05:56:27.222506+00:00
-- url     : https://prove2.me/submissions/62877fef-a7f2-44b5-b38c-b6cb4daca402

-- Generated from ChapterDisplacedThermalMulti.lean — solution of BookProof.ChapterDisplacedThermalMulti.dtOverlapMulti_pos
import Mathlib
import Definitions.hex_05.hex_61.Def_ChapterDisplacedThermalMulti
import Theorems.hex_31.hex_b7.Thm_BookProof_ChapterDisplacedThermalOverlap_dtOverlap_pos
open BookProof.ChapterDisplacedThermalMulti



noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal


open BookProof.ChapterDisplacedThermalOverlap

variable {n m : ℕ}

variable {n m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (nbar : ℝ≥0) (a b : EuclideanSpace ℝ (Fin n)) :
    0 < dtOverlapMulti nbar a b := Finset.prod_pos fun i _ => dtOverlap_pos nbar (a i) (b i)
