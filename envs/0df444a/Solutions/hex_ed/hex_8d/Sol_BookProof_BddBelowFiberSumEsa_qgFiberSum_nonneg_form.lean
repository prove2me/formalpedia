-- Prove2me | solution 1 for BookProof.BddBelowFiberSumEsa.qgFiberSum_nonneg_form
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T11:38:35.646966+00:00
-- url     : https://prove2.me/submissions/f17fbcaf-f405-4960-b82b-fe46f709c90c

-- Generated from ChapterBddBelowFiberSumEsa.lean — solution of BookProof.BddBelowFiberSumEsa.qgFiberSum_nonneg_form
import Mathlib
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Theorems.hex_dc.hex_96.Thm_BookProof_BddBelowFiberSumEsa_fiberSumHam_nonneg_form
import Theorems.hex_2f.hex_e7.Thm_BookProof_BddBelowFiberSumEsa_contDiff_qgFiberV
import Theorems.hex_f1.hex_70.Thm_BookProof_BddBelowFiberSumEsa_qgFiberV_nonneg
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_56.hex_16.Def_ChapterWallEsaSemibounded
import Definitions.hex_36.hex_c3.Def_ChapterBddBelowWallEsa
open BookProof.BddBelowFiberSumEsa




open MeasureTheory
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallEsaSemibounded
open BookProof.BddBelowWallEsa BookProof.WallEsaSemibounded BookProof.DirectSumEsa
open BookProof.WallEsaSemibounded

noncomputable section

variable {ι : Type*}

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution {M alpha : ℝ} (halpha : 0 < alpha) {d : ℕ} (omega : Fin d → ℝ) :
    SemiboundedBelowOn (fiberCore (Option (Fin d)))
      (fiberSumHam (qgFiberV M alpha omega) (contDiff_qgFiberV M alpha omega)) 0 := fiberSumHam_nonneg_form _ _ (qgFiberV_nonneg halpha omega)
