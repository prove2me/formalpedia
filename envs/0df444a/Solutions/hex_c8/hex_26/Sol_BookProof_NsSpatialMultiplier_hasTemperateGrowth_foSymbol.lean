-- Prove2me | solution 1 for BookProof.NsSpatialMultiplier.hasTemperateGrowth_foSymbol
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T08:20:28.945764+00:00
-- url     : https://prove2.me/submissions/a4da1b68-af33-4fca-b9ce-540f741af0c8

-- Generated from ChapterNsSpatialMomentumMultiplier.lean — solution of BookProof.NsSpatialMultiplier.hasTemperateGrowth_foSymbol
import Mathlib
import Definitions.hex_f6.hex_c5.Def_ChapterNsSpatialMomentumMultiplier
import Theorems.hex_45.hex_61.Thm_BookProof_NsSpatialMultiplier_foSymbolCLM_apply
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
open BookProof.NsSpatialMultiplier




open MeasureTheory SchwartzMap FourierTransform
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]
variable (V) in

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem solution (c : ι → ℝ) (w : ι → V) :
    Function.HasTemperateGrowth (fun x : V => ((foSymbolFn c w x : ℝ) : ℂ)) := by

  have h : (fun x : V => ((foSymbolFn c w x : ℝ) : ℂ))
      = fun x => (Complex.ofRealCLM.comp (foSymbolCLM c w)) x := by
    funext x
    simp [foSymbolCLM_apply]
  rw [h]
  exact ContinuousLinearMap.hasTemperateGrowth _
