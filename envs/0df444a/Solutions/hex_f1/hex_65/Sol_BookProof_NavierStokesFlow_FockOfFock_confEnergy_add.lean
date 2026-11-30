-- Prove2me | solution 1 for BookProof.NavierStokesFlow.FockOfFock.confEnergy_add
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:25:14.327984+00:00
-- url     : https://prove2.me/submissions/6ec21006-b4d1-4459-a919-d409080e1db2

-- Generated from ChapterNavierStokesFockEsa.lean — solution of BookProof.NavierStokesFlow.FockOfFock.confEnergy_add
import Mathlib
import Definitions.hex_b9.hex_03.Def_ChapterNavierStokesFockEsa
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockOfFock



open MeasureTheory



open FullEsa LagrangianEsa

variable {M : Type*} [DecidableEq M]

set_option maxHeartbeats 1000000 in
theorem solution (ω₁ ω₂ : M → ℝ) (n : Conf M) :
    confEnergy (ω₁ + ω₂) n = confEnergy ω₁ n + confEnergy ω₂ n := by

  simp only [confEnergy, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib
