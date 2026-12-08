-- Prove2me | solution 1 for Noba2018.Periodic.profileRightDerivativeClosed
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:33:06.331668+00:00
-- url     : https://prove2.me/submissions/6ec01d8a-fdcd-45aa-bdf0-f6e0f2206ba7

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Theorems.hex_34.hex_51.Thm_Noba2018_Periodic_fixedWindowDerivative
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Real

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Continuity from the right of a fixed convolution window, including the
boundary where the shifted scale argument reaches zero. -/
private theorem fixedWindowRightLimit (V D : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hV : Measurable V) (hD : Measurable D)
    (hVc : ContinuousOn V (Ici 0)) (hI : IntervalIntegrable D volume 0 b) :
    Tendsto (fun y => ∫ u in (0 : ℝ)..b,V (y-u)*D u) (𝓝[>] b)
      (𝓝 (∫ u in (0 : ℝ)..b,V (b-u)*D u)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) b)
  let F y u := V (y-u)*D u
  let K := Icc (0 : ℝ) (b+1)
  have hc : ContinuousOn V K := hVc.mono Icc_subset_Ici_self
  obtain ⟨A,hA⟩ := (show IsCompact K from isCompact_Icc).exists_bound_of_continuousOn hc
  have hν : ∀ᵐ u ∂ν, u ∈ Ioc (0 : ℝ) b := ae_restrict_mem measurableSet_Ioc
  simp only [intervalIntegral.integral_of_le hb]
  change Tendsto (fun y => ∫ u, F y u ∂ν) (𝓝[>] b) (𝓝 (∫ u,F b u ∂ν))
  refine tendsto_integral_filter_of_dominated_convergence (fun u => A*‖D u‖)
    (Eventually.of_forall fun y => by unfold F; fun_prop) ?_
    (hI.1.norm.const_mul A) ?_
  · have hy : ∀ᶠ y in 𝓝[>] b, y ∈ Ioc b (b+1) :=
      Ioc_mem_nhdsGT (by linarith)
    filter_upwards [hy] with y hy
    filter_upwards [hν] with u hu
    change ‖V (y-u)*D u‖ ≤ A*‖D u‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA _ ⟨by linarith [hu.2,hy.1],by linarith [hu.1,hy.2]⟩)
      (norm_nonneg _)
  · filter_upwards [hν] with u hu
    have hu0 : b-u ∈ Ici (0 : ℝ) := mem_Ici.mpr (sub_nonneg.mpr hu.2)
    have hId : Tendsto (id : ℝ → ℝ) (𝓝[>] b) (𝓝 b) := nhdsWithin_le_nhds
    have hsub : Tendsto (fun y : ℝ => y-u) (𝓝[>] b) (𝓝[Ici (0 : ℝ)] (b-u)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa only [id_eq] using hId.sub_const u
      · filter_upwards [show ∀ᶠ y in 𝓝[>] b, y ∈ Ioi b from self_mem_nhdsWithin] with y hy
        exact mem_Ici.mpr (sub_nonneg.mpr (hu.2.trans hy.le))
    exact (((hVc (b-u) hu0).tendsto.comp hsub).mul_const (D u))

open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Differentiate the profile above a nonnegative barrier via the full scale
resolvent and a fixed-window integral. Integration by parts moves the
derivative from V to W and leaves the exact origin term W(0)V(x). -/
private theorem profileRightDerivative (W V D V' : ℝ → ℝ) (r C b x : ℝ) (hb : 0 ≤ b) (hbx : b < x)
    (hWm : Measurable W) (hVm : Measurable V) (hV'm : Measurable V')
    (hWc : ContinuousOn W (Ici 0)) (hVc : ContinuousOn V (Ici 0))
    (hV'c : ContinuousOn V' (Ioi 0))
    (hW : ∀ s > 0, HasDerivAt W (D s) s) (hV : ∀ s > 0, HasDerivAt V (V' s) s)
    (hDI : IntervalIntegrable D volume 0 b)
    (hK : ∀ y, V y-W y = r*convolution W V 0 y)
    (hB : ∀ y > 0, HasDerivAt (Wbar V) (V y) y)
    (hBB : ∀ y > 0, HasDerivAt (Wdouble V) (Wbar V y) y) :
    HasDerivAt (fun y => r*(W y+r*convolution W V b y-r*W b*Wbar V (y-b))/C-
      r*Wdouble V (y-b))
      (r*(V' x-r*W 0*V x-r*(∫ u in (0 : ℝ)..b,V (x-u)*D u))/C-
        r*Wbar V (x-b)) x := by
  let J (y : ℝ) := ∫ u in (0 : ℝ)..b, V (y-u)*W u
  have he (y : ℝ) (hy : b < y) : W y+r*convolution W V b y = V y-r*J y := by
    have hy0 : 0 < y := hb.trans_lt hy
    let B (u : ℝ) := V u*W (y-u)
    have hBc : ContinuousOn B (Icc 0 y) := by
      unfold B
      exact (hVc.mono Icc_subset_Ici_self).mul
        (hWc.comp ((continuous_const.sub continuous_id).continuousOn)
          (fun u hu => mem_Ici.mpr (sub_nonneg.mpr hu.2)))
    have hB1 : IntervalIntegrable B volume 0 (y-b) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (sub_nonneg.mpr hy.le)]
      exact hBc.mono (Icc_subset_Icc_right (sub_le_self _ hb))
    have hB2 : IntervalIntegrable B volume (y-b) y := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (sub_le_self _ hb)]
      exact hBc.mono (Icc_subset_Icc_left (sub_nonneg.mpr hy.le))
    have hReflect : (∫ u in (y-b)..y, B u) = J y := by
      have H := intervalIntegral.integral_comp_sub_left (a := y-b) (b := y)
        (fun u => V (y-u)*W u) y
      simpa only [B,J,sub_self,sub_sub_cancel] using H
    have hSplit := intervalIntegral.integral_add_adjacent_intervals hB1 hB2
    rw [hReflect] at hSplit
    have hId := hK y
    rw [Noba2018.Periodic.convolution,if_neg hy0.not_ge,sub_zero] at hId
    rw [Noba2018.Periodic.convolution,if_neg hy.not_ge]
    change W y+r*(∫ u in (0 : ℝ)..(y-b), B u)=V y-r*J y
    change V y-W y = r*(∫ u in (0 : ℝ)..y, B u) at hId
    rw [← hSplit] at hId
    linarith
  have hWI : IntervalIntegrable W volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact hWc.mono Icc_subset_Ici_self
  have hJD := fixedWindowDerivative V V' W b x hb hbx hVm hV'm hWm
    (hVc.mono Ioi_subset_Ici_self) hV'c hV hWI
  let U (u : ℝ) := V (x-u)
  let U' (u : ℝ) := -(V' (x-u))
  have hcU : ContinuousOn U (uIcc (0 : ℝ) b) := by
    rw [uIcc_of_le hb]
    exact hVc.comp ((continuous_const.sub continuous_id).continuousOn)
      (fun u hu => mem_Ici.mpr (sub_nonneg.mpr (hu.2.trans hbx.le)))
  have hcU' : ContinuousOn U' (uIcc (0 : ℝ) b) := by
    rw [uIcc_of_le hb]
    exact (hV'c.comp ((continuous_const.sub continuous_id).continuousOn)
      (fun u hu => mem_Ioi.mpr (sub_pos.mpr (hu.2.trans_lt hbx)))).neg
  have hdU (u : ℝ) (hu : u ∈ Ioo (min 0 b) (max 0 b)) :
      HasDerivAt U (U' u) u := by
    rw [min_eq_left hb,max_eq_right hb] at hu
    simpa [U,U',Function.comp_def] using (hV (x-u) (sub_pos.mpr (hu.2.trans hbx))).comp u
      ((hasDerivAt_id u).const_sub x)
  have hcW : ContinuousOn W (uIcc (0 : ℝ) b) := by
    rw [uIcc_of_le hb]
    exact hWc.mono Icc_subset_Ici_self
  have hdW (u : ℝ) (hu : u ∈ Ioo (min 0 b) (max 0 b)) : HasDerivAt W (D u) u := by
    rw [min_eq_left hb,max_eq_right hb] at hu
    exact hW u hu.1
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hcU hcW hdU hdW hcU'.intervalIntegrable hDI
  change (∫ u in (0 : ℝ)..b, V (x-u)*D u) = V (x-b)*W b-V (x-0)*W 0-
    ∫ u in (0 : ℝ)..b, -(V' (x-u))*W u at hip
  simp_rw [sub_zero,neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add] at hip
  have hy : 0 < x-b := sub_pos.mpr hbx
  have hlin := (hasDerivAt_id x).sub_const b
  have hI := ((hB (x-b) hy).comp x hlin).const_mul (r*W b)
  have hP := ((hBB (x-b) hy).comp x hlin).const_mul r
  have hv := hV x (hb.trans_lt hbx)
  have hResult := ((((hv.sub (hJD.const_mul r)).sub hI).const_mul r).div_const C).sub hP
  simp only [id_eq,mul_one] at hResult
  have hEq : r*(V' x-r*(∫ u in (0 : ℝ)..b,V' (x-u)*W u)-r*W b*V (x-b))/C-
      r*Wbar V (x-b) =
      r*(V' x-r*W 0*V x-r*(∫ u in (0 : ℝ)..b,V (x-u)*D u))/C-r*Wbar V (x-b) := by
    rw [hip]
    ring
  rw [hEq] at hResult
  apply hResult.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hbx] with y hy'
  change r*(W y+r*convolution W V b y-r*W b*Wbar V (y-b))/C-r*Wdouble V (y-b) =
    r*(V y-r*J y-r*W b*Wbar V (y-b))/C-r*Wdouble V (y-b)
  rw [he y hy']

open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Extend the right-profile formula to the positive barrier by the genuine
right limit; the assertion deliberately excludes x=b=0. -/
theorem solution (W V D V' : ℝ → ℝ) (r C b : ℝ) (hb : 0 ≤ b)
    (hWm : Measurable W) (hVm : Measurable V) (hDm : Measurable D) (hV'm : Measurable V')
    (hWc : ContinuousOn W (Ici 0)) (hVc : ContinuousOn V (Ici 0))
    (hV'c : ContinuousOn V' (Ioi 0))
    (hW : ∀ s > 0, HasDerivAt W (D s) s) (hV : ∀ s > 0, HasDerivAt V (V' s) s)
    (hDI : IntervalIntegrable D volume 0 b)
    (hK : ∀ y, V y-W y = r*convolution W V 0 y)
    (hBc : Continuous (Wbar V))
    (hB : ∀ y > 0, HasDerivAt (Wbar V) (V y) y)
    (hBB : ∀ y > 0, HasDerivAt (Wdouble V) (Wbar V y) y) :
    let F (y : ℝ) := r*(W y+r*convolution W V b y-r*W b*Wbar V (y-b))/C-
      r*Wdouble V (y-b)
    (0 < b → DifferentiableAt ℝ F b) →
    ∀ x > 0, b ≤ x →
      deriv F x = r*(V' x-r*W 0*V x-r*(∫ u in (0 : ℝ)..b,V (x-u)*D u))/C-
        r*Wbar V (x-b) := by
  dsimp only
  intro hBdiff x hx hx'
  let F (y : ℝ) := r*(W y+r*convolution W V b y-r*W b*Wbar V (y-b))/C-
    r*Wdouble V (y-b)
  let J (y : ℝ) := ∫ u in (0 : ℝ)..b,V (y-u)*D u
  let G (y : ℝ) := r*(V' y-r*W 0*V y-r*J y)/C-r*Wbar V (y-b)
  have hAway (z : ℝ) (hz : b < z) : HasDerivAt F (G z) z :=
    profileRightDerivative W V D V' r C b z hb hz hWm hVm hV'm hWc hVc hV'c hW hV hDI hK hB hBB
  change deriv F x = G x
  rcases hx'.lt_or_eq with hx'' | rfl
  · exact (hAway x hx'').deriv
  · have hd : DifferentiableAt ℝ F b := hBdiff hx
    have hcJ := fixedWindowRightLimit V D b hb hVm hDm hVc hDI
    have hcV : Tendsto V (𝓝[>] b) (𝓝 (V b)) :=
      ((hVc b hb).continuousAt (Ici_mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
    have hcV' : Tendsto V' (𝓝[>] b) (𝓝 (V' b)) :=
      ((hV'c b hx).continuousAt (Ioi_mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
    have H : Continuous (fun y : ℝ => Wbar V (y-b)) := hBc.comp (continuous_id.sub continuous_const)
    have hcB := H.continuousAt (x := b) |>.tendsto |>.mono_left (nhdsWithin_le_nhds (s := Ioi b))
    have hG : Tendsto G (𝓝[>] b) (𝓝 (G b)) :=
      ((((hcV'.sub (hcV.const_mul (r*W 0))).sub (hcJ.const_mul r)).const_mul r).div_const C).sub
        (hcB.const_mul r)
    have hF : Tendsto (deriv F) (𝓝[>] b) (𝓝 (G b)) := by
      apply hG.congr'
      filter_upwards [show ∀ᶠ y in 𝓝[>] b, y ∈ Ioi b from self_mem_nhdsWithin] with y hy
      exact (hAway y hy).deriv.symm
    have hR := hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun z hz => (hAway z hz).differentiableAt.differentiableWithinAt)
      hd.continuousAt.continuousWithinAt self_mem_nhdsWithin hF
    exact ((hd.hasDerivAt.hasDerivWithinAt (s := Ici b)).derivWithin (uniqueDiffWithinAt_Ici b)).symm.trans
      (hR.derivWithin (uniqueDiffWithinAt_Ici b))

#print axioms solution
