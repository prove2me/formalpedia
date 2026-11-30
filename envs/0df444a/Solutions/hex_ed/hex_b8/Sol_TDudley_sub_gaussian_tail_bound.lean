-- Prove2me | solution 1 for TDudley.sub_gaussian_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:29.054057+00:00
-- url     : https://prove2.me/submissions/d33c104a-de20-4fc4-9244-9fe0afe8733e

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution {α : Type*} [MeasurableSpace α]
  {X : α → ℝ} {σ_sq : ℝ} {μ : Measure α} [IsFiniteMeasure μ]
  (h_sg : IsSubGaussian X σ_sq μ) (t : ℝ) (ht : 0 ≤ t) :
  μ.real {x | t ≤ X x} ≤ Real.exp (-t^2 / (2 * σ_sq)) := by
  rcases h_sg with ⟨hσ_sq, hX⟩
  convert hX.measure_ge_le ht using 2
  change -t ^ 2 / (2 * σ_sq) = -t ^ 2 / (2 * σ_sq)
  rfl
end TDudley
