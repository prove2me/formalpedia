-- Prove2me | solution 1 for Metric.coveringNumber_le_measure_div
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:46:04.635065+00:00
-- url     : https://prove2.me/submissions/64906203-08b5-4169-b220-2d907bd8e55f

import Theorems.hex_0e.hex_19.Thm_Metric_packingNumber_mul_le_measure
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.NormNum

/-
The measure estimates follow Rémy Degenne's BrownianMotion/Continuity/CoveringNumber.lean
at revision 8fd8dc52830cdd07cf9cc8eadd533e284425fa6f (Apache-2.0).
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} {A C : Set E}

theorem solution [ProperSpace E] (A : Set E) (hε : ε ≠ 0) :
    coveringNumber ε A
      ≤ μ (A + closedEBall (0 : E) (ε / 2)) / μ (closedEBall (0 : E) (ε / 2)) := by
  have hrad : (ε : ℝ≥0∞) / 2 ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hε, by norm_num⟩
  have hpos := (measure_closedEBall_pos μ (0 : E) hrad).ne'
  have hfin : μ (closedEBall (0 : E) (ε / 2)) ≠ ⊤ := by
    rw [show (ε : ℝ≥0∞) / 2 = ↑(ε / 2) by simp, Metric.closedEBall_coe]
    exact (isCompact_closedBall _ _).measure_ne_top
  rw [ENNReal.le_div_iff_mul_le (.inl hpos) (.inl hfin)]
  exact (mul_le_mul_left (show (coveringNumber ε A : ℝ≥0∞) ≤ packingNumber ε A from
    ENat.toENNReal_le.mpr (coveringNumber_le_packingNumber ε A)) _).trans
      (Metric.packingNumber_mul_le_measure μ A ε)
