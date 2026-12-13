-- Prove2me | solution 1 for KLP2012.Bridges.refractionCurvatureAtThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:14:16.347989+00:00
-- url     : https://prove2.me/submissions/1bac4b8f-bbd6-4446-85b7-ed09d8573804

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fd.hex_1e.Thm_KLP2012_Bridges_refractionValuePrimitiveProfile
import Theorems.hex_b7.hex_8c.Thm_KLP2012_Bridges_valueBelowThreshold
import Theorems.hex_cb.hex_74.Thm_KLP2012_Bridges_causalPrimitiveJets
import Theorems.hex_80.hex_45.Thm_KLP2012_Bridges_causalPrimitiveBoundaryCurvature
open MeasureTheory Set Filter KLP2012 Noba2018.Periodic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (q δ φ b : ℝ) (hb : 0<b)
    (hWC : ContDiffOn ℝ 4 W (Ioi (0:ℝ)))
    (hVm : Measurable V) (hV0 : ∀ t<0,V t=0) (hVp : ∀ t≥0,0≤V t)
    (hVc : ContinuousOn V (Ici 0)) (hVM : MonotoneOn V (Ici 0))
    (hf : deriv W b=hFunction V W q δ φ b) (hh : 0<hFunction V W q δ φ b)
    (hVf : ContDiffOn ℝ 1 (refractionValue V W q δ φ b) (Ioi 0)) :
    let H := hFunction V W q δ φ b
    let v := refractionValue V W q δ φ b
    Tendsto (deriv (deriv v)) (𝓝[>] b)
      (𝓝 (((1+δ*V 0)/H)*deriv (deriv W) b)) ∧
    Tendsto (deriv v) (𝓝[>] b) (𝓝 1) := by
  intro H v
  let ρ (t : ℝ) := deriv (deriv W) (b+t)
  let D (t : ℝ) := deriv (deriv (deriv W)) (b+t)
  let C (s : ℝ) := ∫ u in Ioo (0:ℝ) s,ρ u*Wbar V (s-u)
  let K (z : ℝ) := C (z-b)
  have hW' := hWC.deriv_of_isOpen (m:=3) isOpen_Ioi (by decide)
  have hW'' := hW'.deriv_of_isOpen (m:=2) isOpen_Ioi (by decide)
  have hW''' := hW''.deriv_of_isOpen (m:=1) isOpen_Ioi (by decide)
  have hpos (t : ℝ) (ht : 0≤t) : 0<b+t := by linarith
  have hρ (t : ℝ) (ht : 0≤t) : HasDerivAt ρ (D t) t := by
    have hD := ((hW''.differentiableOn (by decide) (b+t) (hpos t ht)).differentiableAt
      (Ioi_mem_nhds (hpos t ht))).hasDerivAt
    simpa only [ρ,D,Function.comp_def,id_eq,mul_one] using
      hD.comp t ((hasDerivAt_id t).const_add b)
  have hD : ContinuousOn D (Ici 0) :=
    hW'''.continuousOn.comp (continuous_const.add continuous_id).continuousOn (fun t ht=>hpos t ht)
  have hCJ := KLP2012.Bridges.causalPrimitiveJets V hV0 hVp hVc hVM hVm ρ D hρ hD
  have hK (x : ℝ) (hx : b<x) : DifferentiableAt ℝ K x :=
    (hCJ (x-b) (sub_pos.mpr hx)).1.comp x (differentiableAt_id.sub_const b)
  have hKv : deriv K=fun z=>deriv C (z-b) := funext (fun _=>deriv_comp_sub_const _ _ _)
  have hKe (x : ℝ) : deriv (deriv K) x=deriv (deriv C) (x-b) := by
    rw [hKv,deriv_comp_sub_const]
  have hK2 (x : ℝ) (hx : b<x) : DifferentiableAt ℝ (deriv K) x := by
    rw [hKv]
    exact (hCJ (x-b) (sub_pos.mpr hx)).2.comp x (differentiableAt_id.sub_const b)
  have hE : v=fun z=>(1/H)*W z+(δ/H)*K z :=
    funext (KLP2012.Bridges.refractionValuePrimitiveProfile W V q δ φ b hb hV0 hVc
      (hW'.of_le (by decide)) hf hh.ne')
  have hD0 (x : ℝ) (hx : b<x) : deriv v x=(1/H)*deriv W x+(δ/H)*deriv K x := by
    have h := (hWC.differentiableOn (by decide) x (hb.trans hx)).differentiableAt (Ioi_mem_nhds (hb.trans hx))
    rw [hE]
    exact ((h.hasDerivAt.const_mul (1/H)).add ((hK x hx).hasDerivAt.const_mul (δ/H))).deriv
  have hDD (x : ℝ) (hx : b<x) :
      deriv (deriv v) x=(1/H)*deriv (deriv W) x+(δ/H)*deriv (deriv C) (x-b) := by
    have h := (hW'.differentiableOn (by decide) x (hb.trans hx)).differentiableAt (Ioi_mem_nhds (hb.trans hx))
    rw [←hKe]
    apply HasDerivAt.deriv
    apply ((h.hasDerivAt.const_mul (1/H)).add ((hK2 x hx).hasDerivAt.const_mul (δ/H))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hD0 y hy
  have hLim := KLP2012.Bridges.causalPrimitiveBoundaryCurvature V hV0 hVp hVc hVM hVm ρ D hρ hD
  have hSub : Tendsto (fun z : ℝ=> z-b) (𝓝[>] b) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun z : ℝ=>z-b) := continuous_id.sub continuous_const
      simpa only [sub_self] using (hc.tendsto b).mono_left (nhdsWithin_le_nhds (s:=Ioi b))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mem_Ioi.mpr (sub_pos.mpr hz)
  have hlimW := ((hW''.continuousOn.continuousAt (Ioi_mem_nhds hb)).continuousWithinAt (s:=Ioi b))
  constructor
  · have hLW : Tendsto (deriv (deriv W)) (𝓝[>] b) (𝓝 (deriv (deriv W) b)) := hlimW
    have hT := (hLW.const_mul (1/H)).add ((hLim.comp hSub).const_mul (δ/H))
    have hV0 : (1/H)*deriv (deriv W) b+δ/H*(V 0*ρ 0)=(1+δ*V 0)/H*deriv (deriv W) b := by
      simp only [ρ,add_zero]; ring
    rw [hV0] at hT
    exact hT.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (hDD z hz).symm)
  · have hS := hVf.deriv_of_isOpen (m:=0) isOpen_Ioi (by decide)
    have hdf := (hVf.differentiableOn one_ne_zero b hb).differentiableAt (Ioi_mem_nhds hb)
    have hWdb := (hWC.differentiableOn (by decide) b hb).differentiableAt (Ioi_mem_nhds hb)
    have hLeft := (hWdb.hasDerivAt.div_const H).hasDerivWithinAt.congr_of_mem
      (s:=Iic b) (f₁:=v)
      (fun t ht=>KLP2012.Bridges.valueBelowThreshold W V q δ φ b t hV0 ht)
      (mem_Iic.mpr le_rfl)
    have e : deriv v b=1 := by
      rw [←hdf.derivWithin (uniqueDiffWithinAt_Iic b),hLeft.derivWithin (uniqueDiffWithinAt_Iic b),hf]
      exact div_self hh.ne'
    have lim : Tendsto (deriv v) (𝓝[>] b) (𝓝 (deriv v b)) :=
      (hS.continuousOn.continuousAt (Ioi_mem_nhds hb)).continuousWithinAt
    simpa only [e] using lim
