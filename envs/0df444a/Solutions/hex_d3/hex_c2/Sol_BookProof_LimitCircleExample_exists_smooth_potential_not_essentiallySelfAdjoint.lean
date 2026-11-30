-- Prove2me | solution 1 for BookProof.LimitCircleExample.exists_smooth_potential_not_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-22T05:50:31.693125+00:00
-- url     : https://prove2.me/submissions/a0b5ddcd-3be0-4852-9ca8-2e3e65de726e

import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6e.hex_9f.Def_ChapterWallDeficiencyObstruction
import Mathlib
import Theorems.hex_5d.hex_a9.Thm_BookProof_LimitCircleExample_contDiff_lcV
import Theorems.hex_69.hex_1a.Thm_BookProof_LimitCircleExample_lcSol_isL2Ode
import Theorems.hex_d2.hex_08.Thm_BookProof_LimitCircleExample_lcSol_ne_zero

import Definitions.hex_b6.hex_c7.Def_ChapterLimitCircleExample
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
open BookProof.ScalaronEsa
open BookProof.ScalaronWallEsa
open BookProof.LimitCircleExample



open MeasureTheory Real
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallDeficiencyObstruction

noncomputable section

theorem solution :
    ∃ (V : ℝ → ℝ) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V),
      ¬ EssentiallySelfAdjointOn (ccDomain ℝ) (wallHam V hV) :=
  ⟨BookProof.LimitCircleExample.lcV, BookProof.LimitCircleExample.contDiff_lcV,
    BookProof.WallDeficiencyObstruction.not_essentiallySelfAdjointOn_of_l2_solution _ _
      BookProof.LimitCircleExample.lcSol_isL2Ode ⟨0, BookProof.LimitCircleExample.lcSol_ne_zero 0⟩⟩
