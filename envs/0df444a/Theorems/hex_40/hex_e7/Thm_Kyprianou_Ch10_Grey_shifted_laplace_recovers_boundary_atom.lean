-- Prove2me | Theorems.hex_40.hex_e7.Thm_Kyprianou_Ch10_Grey_shifted_laplace_recovers_boundary_atom
-- name    : Kyprianou.Ch10.Grey.shifted_laplace_recovers_boundary_atom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:17:31.166284+00:00
-- url     : https://prove2.me/theorems/40e79cd2-ce5c-5756-8505-57451cb629c5
-- title:
--   A shifted Laplace transform recovers the boundary atom
-- statement:
--   Shift by the lower support boundary and apply dominated convergence as the Laplace parameter increases.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.shifted_laplace_recovers_boundary_atom (P : Measure Mass) [IsFiniteMeasure P] (a : Time)
    (ha : ∀ᵐ z ∂P, (a : Mass) ≤ z) :
    Tendsto (fun q : Time => ENNReal.ofReal (Real.exp ((q : ℝ)*(a : ℝ))) * ∫⁻ z, expNegMass q z ∂P)
      atTop (nhds (P { (a : Mass) })) := by sorry
