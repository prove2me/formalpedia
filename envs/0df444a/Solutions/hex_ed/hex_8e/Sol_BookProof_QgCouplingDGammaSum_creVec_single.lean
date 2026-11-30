-- Prove2me | solution 1 for BookProof.QgCouplingDGammaSum.creVec_single
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:23:12.260227+00:00
-- url     : https://prove2.me/submissions/454c3290-2a01-4184-ab5e-d0879305fb49

-- Generated from ChapterQgCouplingDGammaSum.lean — solution of BookProof.QgCouplingDGammaSum.creVec_single
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Theorems.hex_ca.hex_3d.Thm_BookProof_QgCouplingDGammaSum_creVec_eq_sum
import Theorems.hex_9a.hex_c8.Thm_BookProof_FockSecondQuantization_creVec_apply
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.QgCouplingDGammaSum




open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution (k : ℕ) (z : ℂ) (x : FockAlg) :
    creVec (Finsupp.single k z) x = z • creA k x := by

  classical
  rcases eq_or_ne z 0 with hz | hz
  · simp [hz, creVec_apply]
  · rw [creVec_eq_sum (L := {k}) (by simp [Finsupp.support_single_ne_zero k hz])]
    simp
