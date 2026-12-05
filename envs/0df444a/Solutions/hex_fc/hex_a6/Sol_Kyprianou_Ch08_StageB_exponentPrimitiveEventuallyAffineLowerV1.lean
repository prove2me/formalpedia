-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.exponentPrimitiveEventuallyAffineLowerV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:58:21.41917+00:00
-- url     : https://prove2.me/submissions/aa04df51-d94c-49be-b078-fe9b24cfce5b

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set Topology
open scoped Topology
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (r b : ℝ) (hr : 0 < r)
    (hI : ∀ u ≥ 0, IntervalIntegrable g volume 0 u)
    (hLarge : ∃ T > 0, ∀ u ≥ T, r*b ≤ g u) :
    let A := fun u : ℝ => (1/r) * (∫ v in (0 : ℝ)..u, g v)
    ContinuousOn A (Ici (0 : ℝ)) ∧
    ∃ C T : ℝ, ∀ u ≥ T, b*u + C ≤ A u := by
  intro A
  constructor
  · intro u hu
    have hu' : 0 ≤ u := hu
    have hsub : Ici (0 : ℝ) ∩ Iio (u+1) ∈ 𝓝[Ici 0] u :=
      inter_mem self_mem_nhdsWithin ((nhdsWithin_le_nhds) (Iio_mem_nhds (lt_add_of_pos_right u zero_lt_one)))
    have hOn := intervalIntegral.continuousOn_primitive_interval'
      (hI (u+1) (by linarith)) (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 (u+1))
    have hL : ContinuousWithinAt (fun t : ℝ => ∫ v in (0 : ℝ)..t, g v)
        (uIcc 0 (u+1)) u := hOn (x := u) (by rw [uIcc_of_le (by linarith)]; exact ⟨hu',by linarith⟩)
    have hS : uIcc (0 : ℝ) (u+1) ∈ 𝓝[Ici 0] u := by
      apply mem_of_superset hsub
      rw [uIcc_of_le (by linarith)]
      exact fun t ht => ⟨ht.1,ht.2.le⟩
    exact (hL.mono_of_mem_nhdsWithin hS).const_mul (1/r)
  · obtain ⟨T,hT,hB⟩ := hLarge
    refine ⟨A T-b*T,T,?_⟩
    intro u hu
    have h0u : 0 ≤ u := hT.le.trans hu
    have huI := (hI T hT.le).symm.trans (hI u h0u)
    have hInt := intervalIntegral.integral_mono_on hu
      (intervalIntegrable_const) huI (fun v hv => hB v hv.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
    have hSum := intervalIntegral.integral_add_adjacent_intervals (hI T hT.le) huI
    have hMul := mul_le_mul_of_nonneg_left hInt (one_div_nonneg.mpr hr.le)
    change b*u + ((1/r)*(∫ v in (0 : ℝ)..T, g v)-b*T) ≤ (1/r)*(∫ v in (0 : ℝ)..u, g v)
    rw [← hSum, mul_add]
    have hrb : (1/r)*(r*b) = b := by field_simp
    calc
      b*u + ((1/r)*(∫ v in (0 : ℝ)..T, g v)-b*T) =
          (1/r)*(∫ v in (0 : ℝ)..T, g v) + (u-T)*((1/r)*(r*b)) := by rw [hrb]; ring
      _ ≤ _ := by
        apply add_le_add le_rfl
        convert hMul using 1 <;> ring
