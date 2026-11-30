-- Prove2me | solution 1 for SeveralComplexVariables.polydiscWithRadii_const_eq_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:29:05.090844+00:00
-- url     : https://prove2.me/submissions/e7cfb1ae-2211-45dd-95bc-c9eeeb7a24b4

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {ι : Type*} [Fintype ι] (c : ι → ℂ)
    {R : ℝ} (hR : 0 < R) : polydiscWithRadii c (fun _ => R) = ball c R :=
  (ball_pi c hR).symm
end SeveralComplexVariables
