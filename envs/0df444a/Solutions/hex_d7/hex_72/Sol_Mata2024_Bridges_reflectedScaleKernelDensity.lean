-- Prove2me | solution 1 for Mata2024.Bridges.reflectedScaleKernelDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:19.497163+00:00
-- url     : https://prove2.me/submissions/2d70a7e7-dd77-47f5-a4f5-8af8d326fec6

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_aa.hex_9a.Thm_Mata2024_Bridges_scaleConvolutionContinuousPrimitive
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (b C k : ℝ) (hb : 0<b) (hC : 0≤C)
    (W u d f : ℝ→ℝ) (hmon : Monotone W) (hW : Continuous W) (hZ : ∀ t≤0,W t=0)
    (hD : ∀ t>0,DifferentiableAt ℝ W t)
    (hm : Measurable f) (hf : ∀ t∈Ioo 0 b, ‖f t‖≤C)
    (S : Set ℝ) (hS : S⊆Icc 0 b) (hU : DensityOn u d S) (huc : ContinuousOn u S) (hUc : ContinuousOn d S) :
    let G (x : ℝ) := k*u x-∫ y in Ioo 0 b, f y*W (x-y)
    ∃ D : ℝ→ℝ, DensityOn G D S ∧ ContinuousOn D S ∧ ContinuousOn G S := by
  obtain ⟨E,hEc,hE,hG⟩ :=
    Mata2024.Bridges.scaleConvolutionContinuousPrimitive b C hb hC W f hmon hW hZ hD hm hf
  let D (x : ℝ) := k*d x-E x
  have K : ContinuousOn D S := (hUc.const_mul k).sub hEc.continuousOn
  refine ⟨D,⟨(hU.1.const_mul k).sub hE.1,?_,?_⟩,K,(huc.const_mul k).sub (hG.mono hS)⟩
  · intro x hx
    have H := K x hx
    have hball : {y : ℝ | D y∈Metric.ball (D x) 1} ∈ 𝓝[S] x :=
      H (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨A,hA,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hball
    obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hA
    refine ⟨ε,|D x|+1,hε,fun y hy => ?_⟩
    have hY : y∈Metric.ball x ε := by
      rw [Metric.mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
    have H' := hSub ⟨hB hY,hy.1⟩
    change dist (D y) (D x)<1 at H'
    rw [Real.dist_eq] at H'
    linarith [abs_sub_abs_le_abs_sub (D y) (D x)]
  · intro x hx y hy hxy
    obtain ⟨hI,hUx⟩ := hU.2.2 x hx y hy hxy
    obtain ⟨hJ,hEx⟩ := hE.2.2 x (hS hx) y (hS hy) hxy
    refine ⟨(hI.const_mul k).sub hJ,?_⟩
    change k*u y-(∫ z in Ioo (0:ℝ) b,f z*W (y-z)) -
      (k*u x-(∫ z in Ioo (0:ℝ) b,f z*W (x-z))) = ∫ t in x..y,D t
    unfold D
    rw [intervalIntegral.integral_sub (hI.const_mul k) hJ,intervalIntegral.integral_const_mul,
      ←hUx,←hEx]
    ring
