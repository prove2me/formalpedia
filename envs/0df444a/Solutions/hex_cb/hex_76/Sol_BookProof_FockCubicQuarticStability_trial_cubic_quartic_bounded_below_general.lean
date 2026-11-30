-- Prove2me | solution 1 for BookProof.FockCubicQuarticStability.trial_cubic_quartic_bounded_below_general
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T12:12:06.446424+00:00
-- url     : https://prove2.me/submissions/24b548d5-ec5c-47f3-883b-1ec599f411e7

-- Generated from ChapterFockCubicQuarticStability.lean — solution of BookProof.FockCubicQuarticStability.trial_cubic_quartic_bounded_below_general
import Mathlib
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
import Theorems.hex_77.hex_56.Thm_BookProof_FockCubicQuarticStability_numberForm_cubic_quartic_bounded_below
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockCubicQuarticStability



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockCubicUnbounded
open BookProof.FockSecondQuantization

set_option maxHeartbeats 1000000 in
theorem solution (k : ℕ) (lam : ℝ) (u : FockAlg) :
    -(2 * lam ^ 4 + lam ^ 2 + 1 / 8) * ‖toLp u‖ ^ 2
      ≤ numberQuad u
        + lam * (inner ℂ (toLp u) (toLp (cubeA k u)) : ℂ).re
        + (inner ℂ (toLp u) (toLp (quartA k u)) : ℂ).re := by

  have h := numberForm_cubic_quartic_bounded_below k (mu := 1) (lam := lam) zero_le_one u
  have hconst : (2 * lam ^ 2 + (2 * lam ^ 2 + 1 / 2 - 1) ^ 2 / 2)
      = 2 * lam ^ 4 + lam ^ 2 + 1 / 8 := by ring
  rw [hconst] at h
  simpa using h
