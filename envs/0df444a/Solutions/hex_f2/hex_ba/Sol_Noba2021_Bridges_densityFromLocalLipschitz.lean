-- Prove2me | solution 1 for Noba2021.Bridges.densityFromLocalLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:00:43.839859+00:00
-- url     : https://prove2.me/submissions/8e5bf995-11a5-4ace-a2cd-1c3e45287d28

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : LocallyLipschitzOn (Ioi 0) f) :
    DensityOn f (deriv f) (Ioi 0) := by
  refine ⟨measurable_deriv f,?_,?_⟩
  · intro x hx
    obtain ⟨C,V,hV,hC⟩ := hf hx
    have H : V ∈ 𝓝 x := (isOpen_Ioi.nhdsWithin_eq hx) ▸ hV
    obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp H
    refine ⟨ε,C,hε,?_⟩
    intro y hy
    have hy' : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      rcases hy with ⟨_,h₁,h₂⟩
      exact ⟨by linarith,by linarith⟩
    have Hy : V ∈ 𝓝 y := mem_of_superset (Metric.isOpen_ball.mem_nhds hy') hεV
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitzOn Hy hC
  · intro x hx y hy hxy
    have hsub : uIcc x y ⊆ Ioi (0:ℝ) := by
      rw [uIcc_of_le hxy]
      exact fun u hu => hx.trans_le hu.1
    obtain ⟨K,hK⟩ := (hf.mono hsub).exists_lipschitzOnWith_of_compact isCompact_uIcc
    have hA := hK.absolutelyContinuousOnInterval
    exact ⟨hA.intervalIntegrable_deriv,hA.integral_deriv_eq_sub.symm⟩
