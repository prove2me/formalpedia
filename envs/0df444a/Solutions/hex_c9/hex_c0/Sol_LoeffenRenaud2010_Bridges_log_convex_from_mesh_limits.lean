-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.log_convex_from_mesh_limits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:53:01.272314+00:00
-- url     : https://prove2.me/submissions/497bf288-146b-475d-9928-d9c65782bf3b

import Theorems.hex_85.hex_d7.Thm_LoeffenRenaud2010_Bridges_log_convex_sequence_mesh_secants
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

theorem solution (z : ℝ → ℝ)
    (hz : ∀ x > 0, 0 < z x) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (v : ℕ → ℕ → ℝ) (hv : ∀ (n j : ℕ), 0 < j → 0 < v n j)
    (hLC : ∀ (n j : ℕ), 0 < j → (v n (j+1))^2 ≤ v n j * v n (j+2))
    (I : ℝ → ℕ → ℕ)
    (hI : ∀ x > 0, ∀ᶠ n in Filter.atTop, 0 < I x n)
    (hC : ∀ x > 0, Filter.Tendsto (fun n => (I x n : ℝ)*h n) Filter.atTop (nhds x))
    (hV : ∀ x > 0, Filter.Tendsto (fun n => v n (I x n)) Filter.atTop (nhds (z x))) :
    ConvexOn ℝ (Ioi 0) (fun x => Real.log (z x)) := by
  apply convexOn_iff_slope_mono_adjacent.mpr
  refine ⟨convex_Ioi _, ?_⟩
  intro x y w hx hw hxy hyw
  have hy : 0 < y := hx.trans hxy
  have hxw : 0 < w := hw
  have hcx := hC x hx
  have hcy := hC y hy
  have hcw := hC w hxw
  have hlx := (hV x hx).log (hz x hx).ne'
  have hly := (hV y hy).log (hz y hy).ne'
  have hlw := (hV w hxw).log (hz w hxw).ne'
  have H₁ := (hly.sub hlx).div (hcy.sub hcx) (sub_ne_zero.mpr hxy.ne')
  have H₂ := (hlw.sub hly).div (hcw.sub hcy) (sub_ne_zero.mpr hyw.ne')
  apply le_of_tendsto_of_tendsto H₁ H₂
  filter_upwards [hI x hx, hcx.eventually_lt hcy hxy, hcy.eventually_lt hcw hyw] with n hin hxn hyn
  have Hxy : I x n < I y n := by exact_mod_cast (lt_of_mul_lt_mul_right hxn (hh n).le)
  have Hyw : I y n < I w n := by exact_mod_cast (lt_of_mul_lt_mul_right hyn (hh n).le)
  exact LoeffenRenaud2010.Bridges.log_convex_sequence_mesh_secants (v n) (hv n) (hLC n) (h n) (hh n)
    (I x n) (I y n) (I w n) hin Hxy Hyw
