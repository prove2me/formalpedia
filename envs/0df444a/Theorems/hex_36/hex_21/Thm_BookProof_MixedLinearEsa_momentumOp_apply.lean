-- Prove2me | Theorems.hex_36.hex_21.Thm_BookProof_MixedLinearEsa_momentumOp_apply
-- name    : BookProof.MixedLinearEsa.momentumOp_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T13:04:32.832932+00:00
-- url     : https://prove2.me/theorems/36219611-b286-493b-a426-c3a9e976a293
-- title:
--   `BookProof.MixedLinearEsa.momentumOp_apply` (m : V) (f : 𝓢(V, ℂ)) (x : V) : (momentumOp m f) x = (-Complex.I) * (fderiv ℝ f x m)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterMixedLinearEsa`.
--
--   `BookProof.MixedLinearEsa.momentumOp_apply` (m : V) (f : 𝓢(V, ℂ)) (x : V) : (momentumOp m f) x = (-Complex.I) * (fderiv ℝ f x m)
--
--   Formalization note: Lean 4 identifier `BookProof.MixedLinearEsa.momentumOp_apply`.

-- Generated from ChapterMixedLinearEsa.lean — theorem BookProof.MixedLinearEsa.momentumOp_apply
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
open BookProof.FourierMultiplierEsa
open BookProof.MixedLinearEsa



open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa BookProof.FarisLavine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem BookProof.MixedLinearEsa.momentumOp_apply (m : V) (f : 𝓢(V, ℂ)) (x : V) :
    (momentumOp m f) x = (-Complex.I) * (fderiv ℝ f x m) := by sorry
