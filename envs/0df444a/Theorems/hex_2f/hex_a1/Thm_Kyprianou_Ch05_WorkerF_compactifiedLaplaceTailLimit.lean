-- Prove2me | Theorems.hex_2f.hex_a1.Thm_Kyprianou_Ch05_WorkerF_compactifiedLaplaceTailLimit
-- name    : Kyprianou.Ch05.WorkerF.compactifiedLaplaceTailLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:37:36.883304+00:00
-- url     : https://prove2.me/theorems/2fa1e8c0-36fb-57c9-9a1c-2a2c6e170190
-- title:
--   compactifiedLaplaceTailLimit
-- statement:
--   Exponentially compactify the finite measures, obtain weak convergence from unit-interval moments, then apply the continuity-set theorem to the image of the strict tail.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Theorems.hex_a4.hex_da.Thm_AvramDividend_Classical_avram_p2_m_uniqueness_unit_moments_imply_weak_convergence
import Theorems.hex_1d.hex_53.Thm_Kyprianou_Ch05_finiteMeasureContinuitySet
import Theorems.hex_5c.hex_e1.Thm_Kyprianou_Ch05_WorkerF_compactificationSupport
import Mathlib.MeasureTheory.Measure.FiniteMeasure
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.compactifiedLaplaceTailLimit
    (N : ℝ → FiniteMeasure ℝ) (R : FiniteMeasure ℝ) (C : ℝ≥0)
    (hmass : ∀ᶠ x in atTop, (N x).mass ≤ C)
    (hs : ∀ᶠ x in atTop, (N x : Measure ℝ) (Iio 0) = 0)
    (hR : (R : Measure ℝ) (Iio 0) = 0)
    (hL : ∀ n : ℕ, Tendsto
      (fun x => ∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(N x : Measure ℝ))
      atTop (nhds (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(R : Measure ℝ))))
    (u : ℝ) (hu : (R : Measure ℝ) {u} = 0) :
    Tendsto (fun x => ((N x : Measure ℝ) (Ioi u)).toReal) atTop
      (nhds (((R : Measure ℝ) (Ioi u)).toReal)) := by
  sorry
