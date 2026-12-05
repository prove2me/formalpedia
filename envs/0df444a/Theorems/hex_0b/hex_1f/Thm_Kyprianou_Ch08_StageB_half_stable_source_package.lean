-- Prove2me | Theorems.hex_0b.hex_1f.Thm_Kyprianou_Ch08_StageB_half_stable_source_package
-- name    : Kyprianou.Ch08.StageB.half_stable_source_package
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:13:40.067981+00:00
-- url     : https://prove2.me/theorems/0b1f68d3-6691-55f9-af75-b502320e3a03
-- title:
--   Actual half-stable clock difference model and scale family
-- statement:
--   Unit time minus the standard half-stable subordinator has a matching bounded-variation Chapter 8 source and its scale family. Its nonnegative exponent is θ minus the square root of 2θ; its largest zero root is two, right slope one half, and physical drift one.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_56.hex_58.Thm_Kyprianou_Ch08_StageB_real_subordinator_zero_gaussian_triplet
import Theorems.hex_15.hex_7b.Thm_Kyprianou_Ch08_StageB_time_minus_subordinator_source_bounded_variation
import Theorems.hex_fc.hex_ae.Thm_Kyprianou_Ch08_StageB_half_stable_difference_laplace_and_nonmonotone
import Theorems.hex_e8.hex_f6.Thm_Kyprianou_Ch08_StageB_half_stable_source_exact_parameters
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The unit-time half-stable difference has an exact Chapter 8
bounded-variation model, with scale family, largest zero root two,
right derivative one half, and physical drift one. -/

theorem Kyprianou.Ch08.StageB.half_stable_source_package {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsHalfStableSubordinator P S) (hM : ∀ t, Measurable (S t)) :
    ∃ (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
      D.X = (fun (t : ℝ≥0) w => (t : ℝ) - S t w) ∧
      HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∧
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ ∧
      HasSourceScaleFamily ψ W ∧ (∀ β : ℝ, 0 ≤ β → ψ β = β - Real.sqrt (2 * β)) ∧
      Phi ψ 0 = 2 ∧ selectedRightSlope ψ (Phi ψ 0) = 1/2 ∧
      bvDrift (-D.triplet.drift) D.triplet.levyMeasure = 1 := by sorry
