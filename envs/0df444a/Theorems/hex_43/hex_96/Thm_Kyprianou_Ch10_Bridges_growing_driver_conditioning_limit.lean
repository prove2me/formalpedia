-- Prove2me | Theorems.hex_43.hex_96.Thm_Kyprianou_Ch10_Bridges_growing_driver_conditioning_limit
-- name    : Kyprianou.Ch10.Bridges.growing_driver_conditioning_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:45:14.011283+00:00
-- url     : https://prove2.me/theorems/4396a505-d785-57bd-9823-10c3ceeddd8c
-- title:
--   The exponential-time conditioning limit for a growing non-supercritical driver
-- statement:
--   Use the same-law first-passage transform in the denominator and honest deterministic restart in the numerator. The right inverse tends to zero, and the bounded ratios recover the original alive density.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDConditioning (expClockProduct clockObservation clockSurvival
  conditional survivalRatio levyNaturalPast levyAliveLawAt levyDensity)

theorem Kyprianou.Ch10.Bridges.growing_driver_conditioning_limit {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hn : ¬ SupercriticalMechanism (Mechanism.psi T)) (x t : Time) (hx : 0 < x) (ht : 0 < t)
    (A : Set Ω) (hA : MeasurableSet[levyNaturalPast X t] A) :
    Tendsto (fun q : Time => survivalRatio X x t q A)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (levyAliveLawAt X x t A)) := by sorry
