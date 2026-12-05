-- Prove2me | Theorems.hex_21.hex_90.Thm_Kyprianou_Ch08_StageB_sourceBVDampedScale_smoothness_iff_jumpTailV1
-- name    : Kyprianou.Ch08.StageB.sourceBVDampedScale_smoothness_iff_jumpTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:03:36.866062+00:00
-- url     : https://prove2.me/theorems/2190e242-b021-58ff-a140-9842370c5591
-- title:
--   Uniform discounted scale smoothness and negative jump tail smoothness
-- statement:
--   For each nonnegative discount a bounded-variation spectrally negative scale gains one derivative relative to the negative jump tail, exactly on the positive half-line.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_86.hex_9d.Thm_Kyprianou_Ch08_StageB_geometricScaleCdf_smoothness_iff_kernelV1
import Theorems.hex_ed.hex_1e.Thm_Kyprianou_Ch08_StageB_chooseScaleDampingWithHalfMassV1
import Theorems.hex_05.hex_34.Thm_Kyprianou_Ch08_StageB_discountedScaleCausalSubcriticalTailV1
import Theorems.hex_e5.hex_6f.Thm_Kyprianou_Ch08_StageB_dampedScalePrimitiveGeometricRenewalV1
import Theorems.hex_76.hex_bc.Thm_Kyprianou_Ch08_StageB_positiveScalePrimitiveContinuousV1
import Theorems.hex_78.hex_8b.Thm_Kyprianou_Ch08_StageB_withDensity_positiveRestriction_eq_of_causalV1
import Theorems.hex_13.hex_43.Thm_Kyprianou_Ch08_StageB_affineExponentialMultiplier_contDiffOn_iffV1
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch08_StageB_contDiffOnIoiIffPrimitivePerturbationV1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.sourceBVDampedScale_smoothness_iff_jumpTailV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ W : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q : ℝ) (hq : 0 ≤ q) (hW : IsQScale ψ q W) (n : ℕ) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) W (Ioi (0 : ℝ)) ↔
      ContDiffOn ℝ n (descendingJumpTail D.triplet.levyMeasure) (Ioi (0 : ℝ)) := by sorry
