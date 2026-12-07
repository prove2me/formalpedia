-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.positive_finite_reciprocal_inverse_recovers_level
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:29:30.494476+00:00
-- url     : https://prove2.me/submissions/310908b5-e1ab-40b7-b03e-64b6a063002b

import Theorems.hex_ac.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_finite_clock_inverse_has_requested_level
import Theorems.hex_b3.hex_5c.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_clock_continuous_before_integrability_horizon
import Theorems.hex_16.hex_d2.Thm_Kyprianou_Ch10_LampertiRepair_positive_right_path_extends_finite_reciprocal_budget
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    (X : Time → ℝ) (hX : Measurable X) (b u : Time)
    (hR : ContinuousWithinAt X (Ici b) b) (hPos : 0 < X b)
    (hFin : Clock.reciprocal (fun t (_ : Unit) => X t) () b ≠ ⊤)
    (hInv : Clock.inverse (Clock.reciprocal (fun t (_ : Unit) => X t) ()) (u : Mass) = (b : Mass)) :
    Clock.reciprocal (fun t (_ : Unit) => X t) () b = (u : Mass) := by
  let A := Clock.reciprocal (fun t (_ : Unit) => X t) ()
  let f (r : ℝ) := Clock.positiveReciprocal (X (Real.toNNReal r))
  have hf : Measurable f := by
    have H := hX.comp measurable_real_toNNReal
    exact Measurable.ite (measurableSet_lt measurable_const H)
      (ENNReal.measurable_ofReal.comp H.inv) measurable_const
  have hMon : Monotone A := fun _ _ hab =>
    lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hab))
  have h0 : A 0 = 0 := by
    simp [A,Clock.reciprocal,Measure.restrict_singleton,Real.volume_singleton]
  obtain ⟨c,hbc,hc⟩ := Kyprianou.Ch10.LampertiRepair.positive_right_path_extends_finite_reciprocal_budget X b hR hPos hFin
  exact Kyprianou.Ch10.LampertiRepair.finite_clock_inverse_has_requested_level A (u : Mass) b hMon (by rw [h0]; exact zero_le) hInv
    (Kyprianou.Ch10.LampertiRepair.finite_occupation_clock_continuous_before_integrability_horizon f hf b c hbc hc)
