-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.analytic_renewal_scale_candidate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:02:57.478807+00:00
-- url     : https://prove2.me/submissions/f0b134db-528e-41e3-a215-b8d0ccbd2989

import Theorems.hex_0d.hex_b1.Thm_LoeffenRenaud2010_Bridges_tilted_renewal_sum_integral
import Theorems.hex_c2.hex_ec.Thm_LoeffenRenaud2010_Bridges_scale_derivative_from_renewal_series
import Theorems.hex_6c.hex_83.Thm_LoeffenRenaud2010_lemma22
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x ≥ (0 : ℝ), 0 ≤ f x)
    (hm : Measurable (fun x : ℝ => if 0 < x then f x else 0))
    (hLC : LoeffenRenaud2010.LogConvex f)
    (hbound : ∃ M : ℝ, ∀ x > (0 : ℝ), f x ≤ M)
    (hLaplace : ∃ l₀ : ℝ, ∀ l > l₀,
       IntegrableOn (fun x => Real.exp (-l*x)*f x) (Ioi 0)) :
    let W := fun x => (∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x)/c
    ContinuousOn W (Ici 0) ∧ MonotoneOn W (Ici 0) ∧ (∀ x ≥ 0, 0 ≤ W x) ∧
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) ∧
    (∀ θ > 0, IntegrableOn (fun x => Real.exp (-θ*x)*f x) (Ioi 0) →
      (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*f x) < 1 →
      IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*W x) =
        (c*θ*(1-(∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*f x)))⁻¹) := by
  let R := fun x => ∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x
  let W := fun x => R x/c
  obtain ⟨z,hz,hzI⟩ := LoeffenRenaud2010.lemma22 f hm hLC hbound hLaplace
  have hzp (x : ℝ) (hx : 0 < x) : 0 ≤ z x :=
    hz.elim (fun h => (h x hx).symm.le) (fun h => (h.1 x hx).le)
  have he (x : ℝ) (hx : 0 ≤ x) : R x = 1 + ∫ y in (0 : ℝ)..x, z y := (hzI x hx).2.2
  have hRP (x : ℝ) (hx : 0 ≤ x) : 0 ≤ R x := by
    rw [he x hx,intervalIntegral.integral_of_le hx]
    have H : 0 ≤ ∫ y in Ioc (0 : ℝ) x, z y :=
      setIntegral_nonneg measurableSet_Ioc (fun y hy => hzp y hy.1)
    linarith
  have contR (x : ℝ) (hx : 0 ≤ x) : ContinuousOn R (Icc 0 x) := by
    have H : ContinuousOn (fun y => ∫ t in (0 : ℝ)..y, z t) (Icc 0 x) := by
      simpa only [uIcc_of_le hx] using intervalIntegral.continuousOn_primitive_interval'
        (hzI x hx).2.1 (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 x)
    exact (H.const_add 1).congr (fun y hy => he y hy.1)
  have hRC : ContinuousOn R (Ici 0) := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hj : Iio (x+1) ∈ 𝓝[Ici (0 : ℝ)] x := nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one x))
    change Tendsto R (𝓝[Ici (0 : ℝ)] x) (𝓝 (R x))
    rw [← nhdsWithin_inter_of_mem hj]
    exact (contR (x+1) (by linarith) x ⟨hx0,by linarith⟩).mono (fun a ha => ⟨ha.2,ha.1.le⟩)
  have hRM : MonotoneOn R (Ici 0) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    rw [he x hx0,he y hy0]
    have hxI := (hzI x hx0).2.1
    have hyI := (hzI y hy0).2.1
    have hxyI := hxI.symm.trans hyI
    rw [← intervalIntegral.integral_add_adjacent_intervals hxI hxyI]
    have hnon : 0 ≤ ∫ t in x..y, z t := by
      rw [intervalIntegral.integral_of_le hxy]
      exact setIntegral_nonneg measurableSet_Ioc (fun u hu => hzp u (hx0.trans_lt hu.1))
    linarith
  obtain ⟨hC1,hLog⟩ := LoeffenRenaud2010.Bridges.scale_derivative_from_renewal_series f W c hc hm hLC
    hbound hLaplace (fun x _ => by dsimp [W,R]; field_simp [hc.ne'])
  refine ⟨hRC.div_const c,fun x hx y hy hxy => div_le_div_of_nonneg_right (hRM hx hy hxy) hc.le,
    fun x hx => div_nonneg (hRP x hx) hc.le,hC1,hLog,?_⟩
  intro θ hθ hf hk
  obtain ⟨hI,hEq⟩ := LoeffenRenaud2010.Bridges.tilted_renewal_sum_integral f θ hθ hpos hf hk
  have hG : (fun x => Real.exp (-θ*x)*W x) = fun x => (Real.exp (-θ*x)*R x)/c := by
    funext x
    dsimp [W]
    ring
  rw [hG]
  refine ⟨hI.div_const c,?_⟩
  change (∫ x in Ioi (0 : ℝ), (Real.exp (-θ*x)*R x)/c) = _
  rw [integral_div,hEq]
  rw [mul_inv, mul_inv]
  ring
