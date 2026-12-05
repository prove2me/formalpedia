-- Prove2me | Theorems.hex_1c.hex_23.Thm_Kyprianou_Ch08_StageB_supremumReflectedPotentialNonsingularV1
-- name    : Kyprianou.Ch08.StageB.supremumReflectedPotentialNonsingularV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:06:57.625725+00:00
-- url     : https://prove2.me/theorems/1c2303fd-d282-59bd-b7c4-12728123c431
-- title:
--   Supremum-reflected killed potential with strictly positive scale derivative
-- statement:
--   For nonnegative discount and a positive right scale derivative at the upper barrier, the actual killed potential of supremum reflection has the scale-function density and atom at zero.
-- source:
--   Kyprianou (2006), Theorem 8.11(i), nonsingular case.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.supremumReflectedPotentialNonsingularV1
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q x a : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x < a) (hd : 0 < derivWithin (W q) (Ici a) a) :
    IsSupremumReflectedPotential P D.X q x a (supremumReflectedScaleResolvent W q x a) := by sorry
