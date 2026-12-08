-- Prove2me | solution 2 for BookProof.energyTransform_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:25:46.823348+00:00
-- url     : https://prove2.me/submissions/e36014cb-7d5d-4c79-86a3-153b3f8506ae

-- Generated from ChapterA4.lean — theorem BookProof.energyTransform_symm
import Mathlib
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open BookProof



open MeasureTheory




variable {R E E' : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] [Module R E] [Module R E']

variable (E F : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
theorem solution
    (Θ : (Lp F 2 (volume : Measure E)) ≃ₗᵢ[ℝ] P)
    (fourierTime : (Lp F 2 (volume : Measure E)) ≃ₗᵢ[ℝ] (Lp F 2 (volume : Measure E))) :
    (energyTransform E F Θ fourierTime).symm = conjugateₗᵢ Θ fourierTime.symm := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
