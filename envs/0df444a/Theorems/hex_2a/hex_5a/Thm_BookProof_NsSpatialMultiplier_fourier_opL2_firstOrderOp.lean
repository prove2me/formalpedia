-- Prove2me | Theorems.hex_2a.hex_5a.Thm_BookProof_NsSpatialMultiplier_fourier_opL2_firstOrderOp
-- name    : BookProof.NsSpatialMultiplier.fourier_opL2_firstOrderOp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:43:00.237498+00:00
-- url     : https://prove2.me/theorems/2a5a237e-0410-456b-9b88-f4b94a9073bd
-- title:
--   `BookProof.NsSpatialMultiplier.fourier_opL2_firstOrderOp` (c : ι → ℝ) (w : ι → V) (f : 𝓢(V, ℂ)) : l2Fourier V (opL2 (firstOrderOp c w) (schwartzEquiv V f)) = (mulSymbolOp (foSymbol
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsSpatialMomentumMultiplier`.
--
--   `BookProof.NsSpatialMultiplier.fourier_opL2_firstOrderOp` (c : ι → ℝ) (w : ι → V) (f : 𝓢(V, ℂ)) : l2Fourier V (opL2 (firstOrderOp c w) (schwartzEquiv V f)) = (mulSymbolOp (foSymbolFn c w) (𝓕 f)).toLp 2 (volume : Measure V)
--
--   Formalization note: Lean 4 identifier `BookProof.NsSpatialMultiplier.fourier_opL2_firstOrderOp`.

-- Generated from ChapterNsSpatialMomentumMultiplier.lean — theorem BookProof.NsSpatialMultiplier.fourier_opL2_firstOrderOp
import Mathlib
import Definitions.hex_f6.hex_c5.Def_ChapterNsSpatialMomentumMultiplier
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.FarisLavine
open BookProof.FourierMultiplierEsa
open BookProof.StrichartzWave
open BookProof.NsSpatialMultiplier



open MeasureTheory SchwartzMap FourierTransform
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

variable (V) in

theorem BookProof.NsSpatialMultiplier.fourier_opL2_firstOrderOp (c : ι → ℝ) (w : ι → V) (f : 𝓢(V, ℂ)) :
    l2Fourier V (opL2 (firstOrderOp c w) (schwartzEquiv V f))
      = (mulSymbolOp (foSymbolFn c w) (𝓕 f)).toLp 2 (volume : Measure V) := by sorry
