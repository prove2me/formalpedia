-- Prove2me | solution 1 for BookProof.NsFieldMomentumInverse.coeFn_cut
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:44:48.379977+00:00
-- url     : https://prove2.me/submissions/7697e09d-5f08-45a0-a741-df123bff9acc

-- Generated from ChapterNsFieldMomentumInverse.lean — solution of BookProof.NsFieldMomentumInverse.coeFn_cut
import Mathlib
import Definitions.hex_30.hex_36.Def_ChapterNsFieldMomentumInverse
import Definitions.hex_f6.hex_c5.Def_ChapterNsSpatialMomentumMultiplier
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.NsFieldMomentumInverse




open MeasureTheory SchwartzMap FourierTransform
open BookProof.NsSpatialMultiplier BookProof.FourierMultiplierEsa BookProof.StrichartzWave

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

set_option maxHeartbeats 1000000 in
theorem solution (m : W) (n : ℕ) (f : Lp ℂ 2 (volume : Measure W)) :
    (cut m n f : W → ℂ) =ᵐ[(volume : Measure W)] (cutSet m n).indicator (f : W → ℂ) := ((MeasureTheory.Lp.memLp f).indicator (measurableSet_cutSet m n)).coeFn_toLp
