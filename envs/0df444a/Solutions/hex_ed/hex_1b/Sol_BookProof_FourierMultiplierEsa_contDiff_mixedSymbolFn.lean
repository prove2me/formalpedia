-- Prove2me | solution 1 for BookProof.FourierMultiplierEsa.contDiff_mixedSymbolFn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T07:15:56.556446+00:00
-- url     : https://prove2.me/submissions/269c90e8-37d7-43fc-bcd1-67a1c9c655e8

-- Generated from ChapterFourierMultiplierEsa.lean — solution of BookProof.FourierMultiplierEsa.contDiff_mixedSymbolFn
import Mathlib
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Theorems.hex_10.hex_9b.Thm_BookProof_FourierMultiplierEsa_contDiff_foSymbolFn
import Theorems.hex_a6.hex_02.Thm_BookProof_StrichartzWave_contDiff_symbolFn
open BookProof.FourierMultiplierEsa




open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 1000000 in
theorem solution (a c : ι → ℝ) (w : ι → V) (κ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mixedSymbolFn a c w κ) := (contDiff_symbolFn c w κ).add (contDiff_foSymbolFn a w)
