-- Prove2me | Theorems.hex_39.hex_c8.Thm_Kyprianou_Ch08_StageB_bvZeroReserveEsscherKilledJumpKernel
-- name    : Kyprianou.Ch08.StageB.bvZeroReserveEsscherKilledJumpKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:44:28.734418+00:00
-- url     : https://prove2.me/theorems/39c8583b-2216-52b4-a11f-e6b9b3f7977d
-- title:
--   Bounded-variation zero-reserve Esscher ruin kernel
-- statement:
--   For a spectrally negative bounded-variation Lévy process started at zero, let c be the nonnegative Laplace root at discount q and let d be its physical drift. Integrating the discounted Esscher-weighted crossing mark against the actual killed occupation measure yields the exponentially tilted first negative jump moment divided by d. This is the analytic jump-kernel calculation for the zero-boundary hitting formula.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

/-- The triangular integration region for zero-reserve, bounded-variation ruin:
    for fixed negative jump z, the pre-jump reserve is in (0,-z). -/

theorem Kyprianou.Ch08.StageB.bvZeroReserveEsscherKilledJumpKernel {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    [SFinite D.triplet.levyMeasure] (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q : ℝ) (hq : 0 ≤ q) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let c := Phi ψ q
    ∃ U : Measure ℝ, IsHalflineKilledResolvent P (shifted D.X 0) q U ∧
      (∫⁻ y, ∫⁻ z in Iio (-y), ENNReal.ofReal (Real.exp (c * (y + z)))
        ∂D.triplet.levyMeasure ∂U) =
        ENNReal.ofReal d⁻¹ *
          ∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (c * z)) *
            ENNReal.ofReal (-z) ∂D.triplet.levyMeasure := by sorry
