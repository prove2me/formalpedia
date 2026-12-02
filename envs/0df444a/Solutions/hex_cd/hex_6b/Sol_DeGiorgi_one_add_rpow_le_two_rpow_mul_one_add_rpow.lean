-- Prove2me | solution 1 for DeGiorgi.one_add_rpow_le_two_rpow_mul_one_add_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:06.925439+00:00
-- url     : https://prove2.me/submissions/18a5056f-a43e-464f-9cc3-7bc42a8a607c

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {t p : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) :
    (1 + t) ^ p ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by
  by_cases ht1 : t ≤ 1
  · have hbase : 1 + t ≤ 2 := by linarith
    have hpow : (1 + t) ^ p ≤ (2 : ℝ) ^ p := by
      exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
    have hfac : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by
      have htp_nonneg : 0 ≤ t ^ p := Real.rpow_nonneg ht p
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) p]
    exact le_trans hpow hfac
  · have ht1' : 1 < t := by linarith
    have hbase : 1 + t ≤ 2 * t := by linarith
    calc
      (1 + t) ^ p ≤ (2 * t) ^ p := by
        exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ = (2 : ℝ) ^ p * t ^ p := by
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) ht]
      _ ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by
        have htp_nonneg : 0 ≤ t ^ p := Real.rpow_nonneg ht p
        have h2_nonneg : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) p
        gcongr
        linarith
end DeGiorgi
