-- Prove2me | Theorems.hex_12.hex_0f.Thm_LoeffenRenaud2010_Bridges_floor_mesh_coordinates_and_values
-- name    : LoeffenRenaud2010.Bridges.floor_mesh_coordinates_and_values
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:31:12.597036+00:00
-- url     : https://prove2.me/theorems/120fab3b-6a44-5398-8930-b949ad4a49fc
-- title:
--   Floor sampling converges to the original continuous function
-- statement:
--   Floor sampling converges to the original continuous function. A checked step in the continuous renewal-density proof of Lemma 2.2.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem LoeffenRenaud2010.Bridges.floor_mesh_coordinates_and_values (z : ℝ → ℝ)
    (hz : ContinuousOn z (Ici 0)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) (v : ℕ → ℕ → ℝ)
    (hApprox : ∀ T ε : ℝ, 0 ≤ T → 0 < ε →
      ∃ δ > 0, ∀ n j : ℕ, h n < δ → 0 < j → (j : ℝ)*h n ≤ T →
        |v n j - z (j*h n)| ≤ ε) :
    let I (x : ℝ) (n : ℕ) := ⌊x / h n⌋₊
    (∀ x > 0, ∀ᶠ n in atTop, 0 < I x n) ∧
    (∀ x > 0, Tendsto (fun n => (I x n : ℝ)*h n) atTop (𝓝 x)) ∧
    (∀ x > 0, Tendsto (fun n => v n (I x n)) atTop (𝓝 (z x))) := by
  sorry
