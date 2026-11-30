-- Prove2me | solution 1 for BookProof.MixedLinearEsa.mixedLinearOp_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T22:01:48.420134+00:00
-- url     : https://prove2.me/submissions/b82a9935-fcea-45f6-b709-85757a89a0d7

-- Generated from ChapterMixedLinearEsa.lean — solution of BookProof.MixedLinearEsa.mixedLinearOp_essentiallySelfAdjoint
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Theorems.hex_69.hex_72.Thm_BookProof_MixedLinearEsa_mixedLinearOp_deficiencyTrivialAt
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.MixedLinearEsa




open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa BookProof.FarisLavine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1000000 in
theorem solution (b m : V) :
    EssentiallySelfAdjointOn (schwartzDomain V) (opL2 (mixedLinearOp b m)) :=
  ⟨mixedLinearOp_deficiencyTrivialAt b m (by simp),
      mixedLinearOp_deficiencyTrivialAt b m (by simp)⟩
