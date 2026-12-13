-- Prove2me | solution 1 for KLP2012.Bridges.thresholdShiftedConvexity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:19:48.956241+00:00
-- url     : https://prove2.me/submissions/39c45c9d-d8be-453c-9731-304762912217

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (D : ℝ → ℝ) (r : ℝ) (hr : 0<r)
    (hD : StrictConvexOn ℝ (Ioi 0) D)
    (hI : IntegrableOn (fun u=>Real.exp (-r*u)*D u) (Ioi 0)) :
    StrictConvexOn ℝ (Ici 0) (fun b=>r*Real.exp (r*b)*∫ y in Ioi b,Real.exp (-r*y)*D y) := by
  let F (b u : ℝ) := Real.exp (-r*u)*D (b+u)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let H (b : ℝ) := r*Real.exp (r*b)*∫ y in Ioi b,Real.exp (-r*y)*D y
  have hTrans (b : ℝ) (hb : 0≤b) : Integrable (F b) μ ∧ H b=r*(∫ u,F b u ∂μ) := by
    have i : IntegrableOn (fun u=>Real.exp (-r*u)*D u) (Ioi (b+0)) :=
      hI.mono_set (Ioi_subset_Ioi (by simpa using hb))
    have E := RefractedLevy2010.Bridges.translateTailLaplace D r b 0 i
    refine ⟨E.1,?_⟩
    have hh := E.2
    simp only [RefractedLevy2010.tailLaplace,add_zero] at hh
    rw [hh]
    ring
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx0 : 0≤x := hx
  have hy0 : 0≤y := hy
  let w := a*x+b*y
  have hw : 0≤w := by dsimp [w]; positivity
  have iX := (hTrans x hx0).1
  have iY := (hTrans y hy0).1
  have iW := (hTrans w hw).1
  let J (u : ℝ) := a*F x u+b*F y u-F w u
  have iJ : Integrable J μ := ((iX.const_mul a).add (iY.const_mul b)).sub iW
  have hp (u : ℝ) (hu : 0<u) : 0<J u := by
    have h1 : x+u ∈ Ioi 0 := by exact add_pos_of_nonneg_of_pos hx0 hu
    have h2 : y+u ∈ Ioi 0 := by exact add_pos_of_nonneg_of_pos hy0 hu
    have h3 : x+u ≠ y+u := fun h=>hxy (add_right_cancel h)
    have HH := hD.2 h1 h2 h3 ha hb hab
    simp only [smul_eq_mul] at HH
    have hArg : a*(x+u)+b*(y+u)=w+u := by
      dsimp [w]
      calc
        _ = a*x+b*y+(a+b)*u := by ring
        _ = _ := by rw [hab,one_mul]
    rw [hArg] at HH
    have hn := mul_pos (Real.exp_pos (-r*u)) (sub_pos.mpr HH)
    dsimp only [J,F]
    linarith only [hn,show Real.exp (-r*u)*(a*D (x+u)+b*D (y+u)-D (w+u))=
      a*(Real.exp (-r*u)*D (x+u))+b*(Real.exp (-r*u)*D (y+u))-Real.exp (-r*u)*D (w+u) by ring]
  have hJ : 0<∫ u,J u ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae ?_ iJ).2
    · have hμ : 0<μ (Ioi (0:ℝ)) := by simp [μ,Measure.restrict_apply]
      exact hμ.trans_le (measure_mono fun u hu=>(hp u hu).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with u hu
      exact (hp u hu).le
  have eJ : (∫ u,J u ∂μ)=a*(∫ u,F x u ∂μ)+b*(∫ u,F y u ∂μ)-(∫ u,F w u ∂μ) := by
    dsimp only [J]
    have E := integral_sub ((iX.const_mul a).add (iY.const_mul b)) iW
    simp only [Pi.add_apply,Pi.sub_apply] at E
    rw [E,integral_add (iX.const_mul a) (iY.const_mul b),integral_const_mul,integral_const_mul]
  simp only [smul_eq_mul]
  change H w<a*H x+b*H y
  rw [(hTrans w hw).2,(hTrans x hx0).2,(hTrans y hy0).2]
  rw [eJ] at hJ
  nlinarith only [mul_pos hr hJ]
