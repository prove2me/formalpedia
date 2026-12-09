-- Prove2me | solution 1 for Renaud2019.Parisian.logconvex_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:58:51.99322+00:00
-- url     : https://prove2.me/submissions/9421bb32-4198-4897-8dad-aba4282c108f

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_d4.hex_3a.Thm_LoeffenRenaud2010_theorem12
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_a0.hex_1f.Thm_AvramDividend_Classical_chat07_scale_weighted_deriv_integrable_positive_halfline
import Theorems.hex_6f.hex_5a.Thm_Renaud2019_Parisian_Bridges_secondScaleBasic
import Theorems.hex_9d.hex_4c.Thm_Renaud2019_Parisian_Bridges_secondScaleOrderBoundary
import Theorems.hex_e4.hex_9f.Thm_Renaud2019_Parisian_Bridges_shiftedWeightedDifferentiable
import Theorems.hex_28.hex_87.Thm_Renaud2019_Parisian_Bridges_expWeightedMeasure
import Theorems.hex_24.hex_fe.Thm_Renaud2019_Parisian_Bridges_shiftedAveragePosAndGrowth
import Theorems.hex_07.hex_12.Thm_Renaud2019_Parisian_Bridges_shiftedLogConvexAverage
import Theorems.hex_84.hex_31.Thm_Renaud2019_Parisian_Bridges_shiftedStrictConvexAverage
import Theorems.hex_1a.hex_a0.Thm_Renaud2019_Parisian_Bridges_laplacePole
import Theorems.hex_88.hex_21.Thm_Renaud2019_Parisian_Bridges_derivativeGrowthFromLaplacePole
import Theorems.hex_9b.hex_7f.Thm_Renaud2019_Parisian_Bridges_classicalDerivativeMinimum

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L) :
    let g := parisianDeriv L p q W
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) ∧
    LoeffenRenaud2010.LogConvex g ∧ StrictConvexOn ℝ (Ici 0) g ∧ ContinuousOn g (Ici 0) ∧
    Tendsto g atTop atTop ∧
    IsGreatest (classicalMinimisers W) (classicalBarrier W) ∧
    StrictMonoOn g (Ioi (classicalBarrier W)) := by
  let α := phi L q
  let θ := phi L (p+q)
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let f := deriv W
  let c := classicalBarrier W
  have hn : Noba2018.Periodic.RiskModel L := by
    refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
    exact le_rfl
  have h0 : L.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ, laplaceExponent]
  have hlarge (k : ℝ) : ∃ t : ℝ, 0 < t ∧ k < L.ψ t := by
    let j := max k 1 + 1
    have hj : 0 < j := by dsimp [j]; linarith [le_max_right k (1 : ℝ)]
    obtain ⟨ht, hroot, _⟩ := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hn j hj
    exact ⟨_, ht, by rw [hroot.1.2]; dsimp [j]; linarith [le_max_left k (1 : ℝ)]⟩
  have hCψ := levy_laplace_exponent_continuousOn_nonnegative L
  obtain ⟨hRoot, hDom⟩ := Kyprianou.Ch08.StageB.source_result81_convex_root_bridge
    L.ψ h0 (levy_laplace_exponent_convexOn_nonnegative L)
    (hCψ.mono Ioi_subset_Ici_self) hlarge q hq
  have hR : L.ψ α = q := hRoot.2.1.2
  have hDomain (s : ℝ) (hs : α < s) : q < L.ψ s :=
    (hDom s (hpositiveRoot.trans hs).le).1 hs
  have hWL (s : ℝ) (hs : α < s) :=
    hW.2.2.2.2 s (hpositiveRoot.trans hs).le (hDomain s hs)
  have hcψ : ContinuousWithinAt L.ψ (Ioi α) α :=
    (hCψ α hpositiveRoot.le).mono (fun x hx => (hpositiveRoot.trans hx).le)
  have hPole := Bridges.laplacePole L.ψ W α q hcψ hR hDomain
    (fun s hs => by simpa only [neg_mul] using (hWL s hs).2)
  obtain ⟨hC, hLC⟩ := LoeffenRenaud2010.theorem12 L hL.1 q hq W hW hlc
  have hD (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ W x :=
    (hC.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hCv : ConvexOn ℝ (Ioi 0) f := by
    rcases hLC with hz | ⟨hpos, hlog⟩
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
  obtain ⟨hTop, _⟩ := Bridges.derivativeGrowthFromLaplacePole W α hpositiveRoot hW.2.1
    hW.2.2.2.1 hD hCv (fun s hs => by simpa only [neg_mul] using (hWL s hs).1) hPole
  have hLC' : (∀ x > 0, 0 < f x) ∧ ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)) := by
    rcases hLC with hz | hh
    · obtain ⟨a, ha⟩ := ((tendsto_atTop.1 hTop) 1 |>.and (eventually_gt_atTop (0 : ℝ))).exists
      have hh := hz a ha.2
      linarith [ha.1]
    · exact hh
  obtain ⟨hcGreat, hcStrict⟩ := Bridges.classicalDerivativeMinimum W (hC.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)) hCv hTop
  have hc : 0 ≤ c := hcGreat.1.1
  obtain ⟨hθ, hθRoot, hθGt, hZNeg, hZTail, hZD⟩ := Bridges.secondScaleBasic L hL p q hp hq W hW
  have hθQ : q < L.ψ θ := hDomain θ hθGt
  have hθI := (hW.2.2.2.2 θ hθ.le hθQ).1
  have hθDI := chat07_scale_weighted_deriv_integrable_positive_halfline L q W hW θ hθ.le hθQ
  have hPD := Bridges.shiftedWeightedDifferentiable W θ hθ.le hW.2.1 hW.2.2.2.1 hW.2.2.1 hD
    (by simpa only [neg_mul] using hθI) (by simpa only [neg_mul] using hθDI)
  have hWM : Monotone W := by
    intro x y hxy
    by_cases hx : x < 0
    · rw [hW.1 x hx]
      by_cases hy : y < 0
      · rw [hW.1 y hy]
      · exact hW.2.1 y (le_of_not_gt hy)
    · exact hW.2.2.2.1 (le_of_not_gt hx) ((le_of_not_gt hx).trans hxy) hxy
  have hZPos (x : ℝ) (hx : 0 ≤ x) : Z x = Real.exp (θ*x) -
      p*(∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y) := by
    simp only [Z, parisianScale, secondScale, if_pos hx,
      AvramDividend.Penalty2015.exponentialScale, if_neg (not_lt.mpr hx)]
    change Real.exp (θ*x) + (q - L.ψ θ)*(∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y) = _
    rw [hθRoot]
    ring
  obtain ⟨_,hZC,_,_⟩ := Bridges.secondScaleOrderBoundary W Z p θ hp hθ hWM hW.2.2.1
    (by simpa only [neg_mul] using hθI) hZNeg hZPos hZTail hZD
  have hgC : ContinuousOn g (Ici 0) := hZC.continuousOn.const_mul θ |>.sub (hW.2.2.1.const_mul p)
  let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y : ℝ => ENNReal.ofReal (p*Real.exp (-θ*y)))
  obtain ⟨hFin,hν,hMass,hνF⟩ := Bridges.expWeightedMeasure p θ hp hθ
  haveI : IsFiniteMeasure ν := hFin
  have hAvgI (x : ℝ) (hx : 0 ≤ x) : Integrable (fun y => f (x+y)) ν :=
    (hνF _).1.mpr (hPD x hx).1
  let G (x : ℝ) := ∫ y, f (x+y) ∂ν
  have hEq : EqOn G g (Ici 0) := by
    intro x hx
    change (∫ y, f (x+y) ∂ν) = θ*Z x-p*W x
    rw [(hνF _).2, (hPD x hx).2, show Z x = _ from hZTail x]
    ring
  obtain ⟨hAvgPos,hAvgTop⟩ := Bridges.shiftedAveragePosAndGrowth f ν hν (hMass 0 le_rfl) hLC'.1 hTop hAvgI
  have hAvgLC := Bridges.shiftedLogConvexAverage f ν hν hLC'.1 hLC'.2 hAvgI hAvgPos
  obtain ⟨hAvgSC,hAvgMono⟩ := Bridges.shiftedStrictConvexAverage f ν c hν
    (hMass (max 0 c) (le_max_left 0 c)) hLC'.1 hLC'.2 hcStrict hAvgI
  rw [max_eq_right hc] at hAvgMono
  refine ⟨hC,hLC,Or.inr ⟨?_,?_⟩, hAvgSC.congr hEq, hgC, ?_, hcGreat, ?_⟩
  · intro x hx
    change 0 < g x
    rw [← hEq (mem_Ici.mpr hx.le)]
    exact hAvgPos x hx.le
  · exact (hAvgLC.subset Ioi_subset_Ici_self (convex_Ioi 0)).congr
      (fun x hx => congrArg Real.log (hEq (mem_Ici.mpr (mem_Ioi.mp hx).le)))
  · exact hAvgTop.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => hEq (mem_Ici.mpr hx))
  · exact hAvgMono.congr (hEq.mono (fun _ h => hc.trans (show c < _ from h).le))
