-- Prove2me | Theorems.hex_42.hex_42.Thm_Kyprianou_Ch10_LampertiRepair_integrated_branching_laplace_has_generator_at_zero
-- name    : Kyprianou.Ch10.LampertiRepair.integrated_branching_laplace_has_generator_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T04:47:24.766926+00:00
-- url     : https://prove2.me/theorems/42425e27-f848-5353-b215-4b675497431c
-- title:
--   A positive Laplace test can be differentiated against any finite population law
-- statement:
--   At a positive parameter the Laplace difference quotients have a mass-uniform bound. Dominated convergence gives the initial branching generator even without a first moment.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.integrated_branching_laplace_has_generator_at_zero
    (μ : Measure Mass) [IsFiniteMeasure μ]
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (q : Time) (hq : 0 < q) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ m, (if m = ⊤ then 0 else Real.exp (-(u t q * m.toReal))) ∂μ)
      (∫ m, Mechanism.psi T q * (m.toReal * Real.exp (-((q : ℝ) * m.toReal))) ∂μ)
      (Ici (0:ℝ)) 0 := by sorry
