-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.gaussianRightScale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:19:54.950083+00:00
-- url     : https://prove2.me/submissions/180f3890-04fc-4d7f-b19c-47ba8a089d55

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_0d.hex_2f.Thm_Renaud2019_Parisian_Bridges_rightScaleRegularity
import Theorems.hex_c1.hex_d6.Thm_Renaud2019_Parisian_logconvex_derivatives
import Theorems.hex_6e.hex_0a.Thm_Renaud2019_Parisian_Bridges_derivativeZeroPlusRightLimit
import Theorems.hex_14.hex_7f.Thm_Renaud2019_Parisian_Bridges_gaussianOriginAllDiscounts
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_4a.hex_26.Thm_Noba2018_Periodic_Bridges_actualPureJumpExponentDoubling
import Theorems.hex_5e.hex_7d.Thm_Noba2018_Periodic_Bridges_finiteNegativeActivityBV
import Theorems.hex_ca.hex_f5.Thm_Noba2018_Periodic_gaussianExponentAsymptotics
import Theorems.hex_7b.hex_9f.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_zero_discount

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q) (hlc : LogConvexTail L) (hσ : 0 < L.σ) :
    let D (x : ℝ) := if x = 0 then 2/L.σ^2 else deriv W x
    W 0 = 0 ∧ derivZeroPlus W = ((2/L.σ^2 : ℝ) : EReal) ∧
      (∀ x ≥ 0, HasDerivWithinAt W (D x) (Ici 0) x) ∧ ContinuousOn D (Ici 0) := by
  let f := deriv W
  have hn : Noba2018.Periodic.RiskModel L := by
    refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
    exact le_rfl
  have hLg : ∃ t : ℝ, 0 < t ∧ ∀ s ≥ t, q < L.ψ s := by
    let j := q+1
    have hj : 0 < j := by dsimp [j]; linarith
    obtain ⟨hα,_,hDom⟩ := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hn j hj
    let t := Noba2018.Periodic.phi L j+1
    have ht : 0 < t := by dsimp [t]; linarith
    refine ⟨t,ht,fun s hs => ?_⟩
    have hαs : Noba2018.Periodic.phi L j < s := by dsimp [t] at hs; linarith
    exact (by dsimp [j]; linarith : q < j).trans ((hDom s (ht.le.trans hs)).mp hαs)
  obtain ⟨hC,hLC,_,_,_,_,hcGreat,_⟩ := logconvex_derivatives L hL 1 q
    (by norm_num) hq W hW hpositiveRoot hlc
  have hD (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ W x :=
    (hC.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hCv : ConvexOn ℝ (Ioi 0) f := by
    rcases hLC with hz | ⟨hpos,hlog⟩
    · exact (convexOn_const (0 : ℝ) (convex_Ioi 0)).congr (fun x hx => (hz x hx).symm)
    · refine ⟨convex_Ioi 0, ?_⟩
      intro x hx y hy a b ha hb hab
      have hxy := hlog.1 hx hy ha hb hab
      calc
        _ = Real.exp (Real.log (f (a • x+b • y))) := (Real.exp_log (hpos _ hxy)).symm
        _ ≤ Real.exp (a • Real.log (f x)+b • Real.log (f y)) :=
          Real.exp_le_exp.mpr (hlog.2 hx hy ha hb hab)
        _ ≤ a • Real.exp (Real.log (f x))+b • Real.exp (Real.log (f y)) :=
          convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
        _ = _ := by rw [Real.exp_log (hpos x hx),Real.exp_log (hpos y hy)]
  let c := classicalBarrier W
  have hc : 0 ≤ c := hcGreat.1.1
  have hSD (x : ℝ) (hx : 0 < x) : scaleDeriv W x = (f x : EReal) := by
    simp [scaleDeriv, f, hx.ne']
  have hcStrict : StrictMonoOn f (Ioi c) := by
    intro x hcx y _ hxy
    have hx : 0 < x := hc.trans_lt hcx
    have hFx : scaleDeriv W c < (f x : EReal) := by
      have hh := hcGreat.1.2 x hx.le
      rw [hSD x hx] at hh
      refine lt_of_le_of_ne hh ?_
      intro he
      have hm : x ∈ classicalMinimisers W := by
        refine ⟨hx.le, fun z hz => ?_⟩
        rw [hSD x hx, ← he]
        exact hcGreat.1.2 z hz
      exact hcx.not_ge (hcGreat.2 hm)
    have hZ : ∃ z, 0 < z ∧ z < x ∧ f z < f x := by
      rcases hc.eq_or_lt with hzero | hc'
      · simp only [← hzero, scaleDeriv, if_pos rfl, derivZeroPlus] at hFx
        have hFreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hFx
        have hEv : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 x :=
          (nhdsGT_basis (0 : ℝ)).mem_of_mem hx
        obtain ⟨z,hz,hzI⟩ := (hFreq.and_eventually hEv).exists
        exact ⟨z,hzI.1,hzI.2,EReal.coe_lt_coe_iff.mp hz⟩
      · rw [hSD c hc'] at hFx
        exact ⟨c,hc',hcx,EReal.coe_lt_coe_iff.mp hFx⟩
    obtain ⟨z,hz,hzx,hzLt⟩ := hZ
    have hSlope := hCv.slope_mono_adjacent (x := z) (y := x) (z := y) hz (hx.trans hxy) hzx hxy
    have hPos := div_pos (sub_pos.mpr hzLt) (sub_pos.mpr hzx)
    exact sub_pos.mp (div_pos_iff_of_pos_right (sub_pos.mpr hxy) |>.mp (hPos.trans_le hSlope))
  have hRL := Bridges.derivativeZeroPlusRightLimit W hCv hcGreat hcStrict
  obtain ⟨h0,h0'⟩ := Bridges.gaussianOriginAllDiscounts L q hq W hW hσ hD hRL hLg
  rw [h0'] at hRL
  exact ⟨h0,h0',Bridges.rightScaleRegularity W (2/L.σ^2) hW.2.2.1 hC
    (EReal.tendsto_coe.mp hRL)⟩
