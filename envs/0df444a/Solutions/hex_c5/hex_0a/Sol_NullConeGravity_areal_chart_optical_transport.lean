-- Prove2me | solution 1 for NullConeGravity.areal_chart_optical_transport
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:56:23.982073+00:00
-- url     : https://prove2.me/submissions/07cb79d3-a23c-4520-8a1f-3e6f8a8c9f65

import Theorems.hex_0c.hex_7a.Thm_XerothNullConeClock_capped_clock_from_focusing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set
open scoped Interval Topology

theorem solution {Y : Type*} (ε : ℝ) (R : Y → ℝ) (hR : ∀ y, 0 < R y)
    (ρ p u affineShear areaShear : Y → ℝ → ℝ)
    (expanding : ∀ y v, v ∈ Icc ε 1 → 0 < p y (u y v))
    (areaChart : ∀ y v, v ∈ Icc ε 1 → ∀ᶠ w in 𝓝 v, ρ y (u y w) = R y * w)
    (chartDifferentiable : ∀ y v, v ∈ Icc ε 1 → DifferentiableAt ℝ (u y) v)
    (slope : ∀ y v, v ∈ Icc ε 1 → HasDerivAt (ρ y) (p y (u y v)) (u y v))
    (raychaudhuri : ∀ y v, v ∈ Icc ε 1 → HasDerivAt (p y)
      (-(ρ y (u y v) / 8) * affineShear y (u y v)) (u y v))
    (shearTransform : ∀ y v, v ∈ Icc ε 1 →
      affineShear y (u y v) = (p y (u y v) / R y) ^ 2 * areaShear y v)
    (shearContinuous : ∀ y, ContinuousOn (areaShear y) (Icc ε 1))
    (shearNonnegative : ∀ y v, v ∈ Icc ε 1 → 0 ≤ areaShear y v)
    (capNonnegative : 0 ≤ ε) :
    let Q := fun y v => v * areaShear y v / 8
    let Xi := fun y v => ∫ w in ε..v, Q y w
    ∀ y v, v ∈ Icc ε 1 →
      HasDerivAt (fun w => Real.log (p y (u y w))) (-Q y v) v ∧
      HasDerivAt (u y) (R y / p y (u y v)) v ∧
      p y (u y v) = p y (u y ε) * Real.exp (-Xi y v) ∧
      p y (u y ε) * (u y v - u y ε) = R y * (∫ w in ε..v, Real.exp (Xi y w)) := by
  let Q := fun y v => v * areaShear y v / 8
  let Xi := fun y v => ∫ w in ε..v, Q y w
  change ∀ y v, v ∈ Icc ε 1 → _
  have chartDeriv (y v) (hv : v ∈ Icc ε 1) : HasDerivAt (u y) (R y / p y (u y v)) v := by
    have hu := (chartDifferentiable y v hv).hasDerivAt
    have hchart : (fun w => ρ y (u y w)) =ᶠ[𝓝 v] (fun w => R y * w) := areaChart y v hv
    have hcomp := ((slope y v hv).comp v hu).congr_of_eventuallyEq hchart.symm
    have hl := (hasDerivAt_id v).const_mul (R y)
    have he := hcomp.unique hl
    have he' : deriv (u y) v = R y / p y (u y v) := by
      apply (eq_div_iff (expanding y v hv).ne').2
      simpa only [mul_one, mul_comm] using he
    rwa [he'] at hu
  have logDeriv (y v) (hv : v ∈ Icc ε 1) :
      HasDerivAt (fun w => Real.log (p y (u y w))) (-Q y v) v := by
    have hp := ((raychaudhuri y v hv).comp v (chartDeriv y v hv)).log (expanding y v hv).ne'
    change HasDerivAt (fun w => Real.log (p y (u y w)))
      (-(ρ y (u y v) / 8) * affineShear y (u y v) * (R y / p y (u y v)) / p y (u y v)) v at hp
    have hchart : (fun w => ρ y (u y w)) =ᶠ[𝓝 v] (fun w => R y * w) := areaChart y v hv
    have hr : ρ y (u y v) = R y * v := hchart.eq_of_nhds
    have rate : -(ρ y (u y v) / 8) * affineShear y (u y v) *
        (R y / p y (u y v)) / p y (u y v) = -Q y v := by
      rw [hr, shearTransform y v hv]
      dsimp [Q]
      field_simp [(hR y).ne', (expanding y v hv).ne']
    rwa [rate] at hp
  intro y v hv
  have sub : Icc ε v ⊆ Icc ε 1 := Icc_subset_Icc_right hv.2
  have hQ : ContinuousOn (Q y) (Icc ε v) :=
    ((continuous_id.continuousOn.mul (shearContinuous y)).div_const _).mono sub
  have hpos : ∀ w ∈ Icc ε v, 0 ≤ Q y w := fun w hw =>
    div_nonneg (mul_nonneg (capNonnegative.trans hw.1) (shearNonnegative y w (sub hw))) (by norm_num)
  have hd : ∀ w ∈ Icc ε v, HasDerivAt (fun z => Real.log (p y (u y z))) (-Q y w) w :=
    fun w hw => logDeriv y w (sub hw)
  have clock := XerothNullConeClock.capped_clock_from_focusing ε v (R y) hv.1 (hR y)
    (fun w => p y (u y w)) (Q y) (u y) (fun w hw => expanding y w (sub hw))
    hQ hpos hd (fun w hw => chartDeriv y w (sub hw))
  refine ⟨logDeriv y v hv, chartDeriv y v hv, ?_, clock.1⟩
  have hlogIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w => Real.log (p y (u y w))) (f' := fun w => -Q y w)
    (by simpa only [uIcc_of_le hv.1] using hd)
    (hQ.neg.intervalIntegrable_of_Icc hv.1)
  rw [intervalIntegral.integral_neg] at hlogIntegral
  have hlog : Real.log (p y (u y v)) = Real.log (p y (u y ε)) - Xi y v := by
    dsimp [Xi]
    linarith
  have firstCap := expanding y ε ⟨le_rfl, hv.1.trans hv.2⟩
  rw [← Real.exp_log (expanding y v hv), hlog, sub_eq_add_neg, Real.exp_add,
    Real.exp_log firstCap]
