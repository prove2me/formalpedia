-- Prove2me | Theorems.hex_16.hex_50.Thm_Kyprianou_Ch10_Grey_actual_branching_generator_compact_representation
-- name    : Kyprianou.Ch10.Grey.actual_branching_generator_compact_representation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:34:21.275336+00:00
-- url     : https://prove2.me/theorems/16508ab1-4014-57f3-ae9f-222c5fbe4da9
-- title:
--   The actual branching generator has an atom-free compact compensated representation
-- statement:
--   Use the genuine finite transition laws at time h and initial mass h squared, apply their affine Laplace limits, then exclude the infinite atom.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.actual_branching_generator_compact_representation
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : Time → Time → Time) (hu : HasCumulant Y u)
    (ψ : ℝ → ℝ) (h0 : ∀ q : Time, u 0 q = q)
    (hD : ∀ q : Time, HasDerivWithinAt (fun h : ℝ => (u h.toNNReal q : ℝ))
      (-ψ q) (Ici 0) 0)
    (hψ : ContinuousWithinAt ψ (Ioi 0) 0) :
    ∃ M : FiniteMeasure Mass, (M : Measure Mass) {⊤} = 0 ∧
      ∀ q : Time, 0 < q →
      (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2) ∂(M : Measure Mass)) =
        ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1) := by sorry
