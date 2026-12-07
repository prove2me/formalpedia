-- Prove2me | Theorems.hex_16.hex_ce.Thm_Kyprianou_Ch10_Bridges_clock_ratio_forces_limit
-- name    : Kyprianou.Ch10.Bridges.clock_ratio_forces_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:36:48.83454+00:00
-- url     : https://prove2.me/theorems/16ce1d24-320b-57fb-910f-f9a1f95fcc6c
-- title:
--   The bounded conditioning ratio determines its limiting original-law density
-- statement:
--   Fatou applied to the unconditional bounded survival ratio first yields integrability. The normalized ratios then converge by dominated convergence on each original history event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.clock_ratio_forces_limit {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → Time) (hZ : Measurable Z) (x t : Time) (hx : 0 < x) (Φ : Time → Time)
    (hΦ : Tendsto Φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (Csets : Set (Set Ω)) (hUniv : univ ∈ Csets)
    (U : Time → Set Ω → Mass)
    (hU : ∀ q : Time, 0 < q → U q univ ≤ 1)
    (hEq : ∀ (q : Time), 0 < q → ∀ A : Set Ω, A ∈ Csets →
      U q A = expNegMass q (t : Mass) *
        ((∫⁻ w in A, 1 - expNegMass (Φ q) (Z w : Mass) ∂μ) /
          (1 - expNegMass (Φ q) (x : Mass)))) :
    Integrable (fun w => (Z w : ℝ)) μ ∧
      ∀ A : Set Ω, A ∈ Csets →
        Tendsto (fun q => U q A) (nhdsWithin (0 : Time) (Ioi 0))
          (nhds (∫⁻ w in A, ENNReal.ofReal ((Z w : ℝ) / (x : ℝ)) ∂μ)) := by sorry
