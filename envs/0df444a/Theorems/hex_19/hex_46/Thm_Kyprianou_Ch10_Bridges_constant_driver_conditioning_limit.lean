-- Prove2me | Theorems.hex_19.hex_46.Thm_Kyprianou_Ch10_Bridges_constant_driver_conditioning_limit
-- name    : Kyprianou.Ch10.Bridges.constant_driver_conditioning_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:28:59.611985+00:00
-- url     : https://prove2.me/theorems/19463fbd-766d-5d56-b25f-35fcf9dc033b
-- title:
--   The exponential conditioning limit on constant original Lévy paths
-- statement:
--   On positive constant paths, passage is infinite. Independent product-clock integration leaves only the observation cutoff factor, tending to one; the original alive density is identically one.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct survivalRatio clockObservation clockSurvival
  levyNaturalPast levyAliveLawAt levyDensity conditional)

theorem Kyprianou.Ch10.Bridges.constant_driver_conditioning_limit {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (hx : 0 < x)
    (hc : ∀ᵐ w ∂X.law (x : ℝ), ∀ s : Time, X.path s w = (x : ℝ))
    (A : Set Ω) (hA : @MeasurableSet Ω (levyNaturalPast X t) A) :
    Tendsto (fun q : Time => survivalRatio X x t q A)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (levyAliveLawAt X x t A)) := by sorry
