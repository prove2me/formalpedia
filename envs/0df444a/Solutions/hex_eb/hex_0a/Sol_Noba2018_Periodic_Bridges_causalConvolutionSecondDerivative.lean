-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalConvolutionSecondDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:00:08.790787+00:00
-- url     : https://prove2.me/submissions/964af725-3d97-45af-9e8d-8963b5a8e6fb

import Theorems.hex_58.hex_81.Thm_Noba2018_Periodic_Bridges_movingConvolutionDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (C V ρ ρ' : ℝ → ℝ)
    (hV : ContinuousOn V (Ici 0))
    (hρ : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t)
    (hρ' : ContinuousOn ρ' (Ici 0))
    (hC : ∀ t > 0, HasDerivAt C (∫ u in Ioo (0:ℝ) t, ρ u*V (t-u)) t)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv C)
      (V x*ρ 0 + ∫ z in (0:ℝ)..x, V z*ρ' (x-z)) x := by
  have H := Noba2018.Periodic.Bridges.movingConvolutionDeriv V ρ ρ' 0 x hx hV hρ hρ'
  have H' : HasDerivAt (fun t => ∫ z in (0:ℝ)..t, V z*ρ (t-z))
      (V x*ρ 0 + ∫ z in (0:ℝ)..x, V z*ρ' (x-z)) x := by
    simpa only [sub_zero] using H
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  have ht' : 0 < t := ht
  rw [(hC t ht').deriv]
  rw [intervalIntegral.integral_of_le ht'.le,integral_Ioc_eq_integral_Ioo]
  have F := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun z : ℝ => V z*ρ (t-z)) t
  rw [sub_self,sub_zero] at F
  have he (z : ℝ) : V (t-z)*ρ (t-(t-z)) = ρ z*V (t-z) := by
    rw [show t-(t-z)=z by ring,mul_comm]
  simp_rw [he] at F
  rw [intervalIntegral.integral_of_le ht'.le,intervalIntegral.integral_of_le ht'.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at F
  exact F
