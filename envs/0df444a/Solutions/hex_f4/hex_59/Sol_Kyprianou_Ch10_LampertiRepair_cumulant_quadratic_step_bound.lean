-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.cumulant_quadratic_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:54:03.16648+00:00
-- url     : https://prove2.me/submissions/f69f71ca-6f4a-4081-bcff-5aa7ed48e348

import Theorems.hex_d5.hex_6a.Thm_Kyprianou_Ch10_LampertiRepair_ode_last_initial_level_lower_bound
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ q : Time, Mechanism.psi T q ≤ C * (1+(q : ℝ)^2))
    (q : Time) (h : ℝ) (hh : 0 ≤ h) :
    (q : ℝ) - C*(1+(q : ℝ)^2)*h ≤ u h q := by
  let f (t : ℝ) := u t q
  let K := C*(1+(q : ℝ)^2)
  have hK : 0 ≤ K := by positivity
  have hF : ContinuousOn f (Ici 0) := fun t ht => (hu.2 t ht q).2.continuousWithinAt
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt f (-Mechanism.psi T (u t q).toNNReal) t :=
    (hu.2 t ht.le q).2.hasDerivAt (Ici_mem_nhds ht)
  have hD (t : ℝ) (ht : 0 < t) (hqt : f t ≤ f 0) : -K ≤ deriv f t := by
    have hu0 := (hu.2 t ht.le q).1
    have hQ : ((u t q).toNNReal : ℝ) ≤ q := by
      rw [Real.coe_toNNReal _ hu0]
      exact hqt.trans_eq (hu.1 q)
    have hSq : (((u t q).toNNReal : ℝ))^2 ≤ (q : ℝ)^2 :=
      pow_le_pow_left₀ NNReal.zero_le_coe hQ 2
    rw [(hder t ht).deriv]
    apply neg_le_neg
    exact (hBound _).trans (mul_le_mul_of_nonneg_left (add_le_add_right hSq 1) hC)
  have H := Kyprianou.Ch10.LampertiRepair.ode_last_initial_level_lower_bound f K hK hF
    (fun t ht => (hder t ht).differentiableAt) hD h hh
  simpa only [f,K,hu.1 q] using H
