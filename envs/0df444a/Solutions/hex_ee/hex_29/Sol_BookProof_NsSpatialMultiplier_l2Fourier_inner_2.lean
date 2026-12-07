-- Prove2me | solution 2 for BookProof.NsSpatialMultiplier.l2Fourier_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:58:32.573064+00:00
-- url     : https://prove2.me/submissions/9545281c-e618-4154-927f-2b4bae696190

-- Generated from ChapterNsSpatialMomentumMultiplier.lean — theorem BookProof.NsSpatialMultiplier.l2Fourier_inner
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Mathlib
import Definitions.hex_f6.hex_c5.Def_ChapterNsSpatialMomentumMultiplier
open BookProof.NsSpatialMultiplier



open MeasureTheory SchwartzMap FourierTransform
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

variable (V) in
theorem solution (v u : Lp ℂ 2 (volume : Measure V)) :
    (inner ℂ (l2Fourier V v) (l2Fourier V u) : ℂ) = inner ℂ v u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
