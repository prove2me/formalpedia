-- Prove2me | solution 2 for BookProof.StrichartzWave.schwartzEquiv_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:18.09965+00:00
-- url     : https://prove2.me/submissions/62625170-03bd-46bc-ab5d-3bf36cbb7d9d

-- Generated from ChapterStrichartzWave.lean — theorem BookProof.StrichartzWave.schwartzEquiv_coe
import Mathlib
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.StrichartzWave










open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]
theorem solution (f : 𝓢(V, ℂ)) :
    ((schwartzEquiv V f : schwartzDomain V) : Lp ℂ 2 (volume : Measure V))
      = f.toLp 2 (volume : Measure V) := by 
  rfl
