-- Prove2me | solution 1 for Noba2018.Periodic.remark3_2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:03:13.521741+00:00
-- url     : https://prove2.me/submissions/8bd69004-d594-4c8f-b4cc-20797d42efeb

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_e1.hex_fe.Thm_Noba2018_Periodic_laplaceMixtureAnalytic
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
private theorem curvatureBarrierShape (W : ℝ → ℝ)
    (hD : ∀ x > 0, HasDerivAt (deriv W) (iteratedDeriv 2 W x) x)
    (hD2 : ∀ x > 0, HasDerivAt (iteratedDeriv 2 W) (iteratedDeriv 3 W x) x)
    (hpos : ∀ x > 0, 0 < iteratedDeriv 3 W x)
    (hlarge : ∀ᶠ x in atTop, 0 < iteratedDeriv 2 W x) :
    cstar W < ⊤ ∧
    (∀ x, 0 < x → x < classicalBarrier W → iteratedDeriv 2 W x < 0) ∧
    (∀ x > classicalBarrier W, 0 < iteratedDeriv 2 W x) := by
  let D := deriv W
  let F := iteratedDeriv 2 W
  have hC : ContinuousOn F (Ioi 0) := fun x hx => (hD2 x hx).continuousAt.continuousWithinAt
  have hF : StrictMonoOn F (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hC
    intro x hx; rw [interior_Ioi] at hx; rw [(hD2 x hx).deriv]; exact hpos x hx
  have hDc : ContinuousOn D (Ioi 0) := fun x hx => (hD x hx).continuousAt.continuousWithinAt
  by_cases hn : ∃ a > 0, F a < 0
  · obtain ⟨a,ha,hna⟩ := hn
    obtain ⟨b,hab,hpb⟩ := ((eventually_gt_atTop a).and hlarge).exists
    obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc hab.le
      (hC.mono (fun _ hx => ha.trans_le hx.1)) (show (0:ℝ) ∈ Icc (F a) (F b) from ⟨hna.le,hpb.le⟩)
    have hz0 : 0 < z := ha.trans_le hz.1
    have hzleft (x : ℝ) (hx : 0 < x) (hxz : x < z) : F x < 0 := by
      rw [← hzero]
      exact hF hx hz0 hxz
    have hzright (x : ℝ) (hxz : z < x) : 0 < F x := by
      rw [← hzero]
      exact hF hz0 (hz0.trans hxz) hxz
    have hlo : StrictAntiOn D (Ioc 0 z) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc 0 z) (hDc.mono fun _ hx => hx.1)
      intro x hx; rw [interior_Ioc] at hx; rw [(hD x hx.1).deriv]; exact hzleft x hx.1 hx.2
    have hhi : StrictMonoOn D (Ici z) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici z) (hDc.mono fun _ hx => hz0.trans_le hx)
      intro x hx; rw [interior_Ici] at hx; rw [(hD x (hz0.trans hx)).deriv]; exact hzright x hx
    have hzmin (x : ℝ) (hx : 0 < x) (hxz : x ≠ z) : D z < D x := by
      rcases lt_or_gt_of_ne hxz with h | h
      · exact hlo ⟨hx,h.le⟩ ⟨hz0,le_rfl⟩ h
      · exact hhi self_mem_Ici (mem_Ici.mpr h.le) h
    have hmem : z ∈ cstarSet W := ⟨hz0,fun x hx => by
      by_cases he : x = z
      · simp [he]
      · exact (hzmin x hx he).le⟩
    have hcs : cstar W = ENNReal.ofReal z := by
      rw [cstar, if_pos ⟨z,hmem⟩]
      apply le_antisymm
      · exact iInf_le_of_le z (iInf_le_of_le hmem le_rfl)
      · refine le_iInf fun x => le_iInf fun hx => ?_
        by_cases he : x = z
        · simp [he]
        · exact False.elim ((not_lt_of_ge (hx.2 z hz0)) (hzmin x hx.1 he))
    have hc : classicalBarrier W = z := by
      unfold classicalBarrier
      rw [hcs,ENNReal.toReal_ofReal hz0.le]
    rw [hcs,hc]
    exact ⟨ENNReal.ofReal_lt_top,hzleft,hzright⟩
  · have hf (x : ℝ) (hx : 0 < x) : 0 < F x := by
      have hp : 0 < x/2 := half_pos hx
      have hp' : x/2 < x := half_lt_self hx
      exact (le_of_not_gt (fun hn' => hn ⟨x/2,hp,hn'⟩)).trans_lt (hF hp hx hp')
    have hdm : StrictMonoOn D (Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hDc
      intro x hx; rw [interior_Ioi] at hx; rw [(hD x hx).deriv]; exact hf x hx
    have hEmpty : ¬ (cstarSet W).Nonempty := by
      rintro ⟨x,hx,hxm⟩
      have hx' : 0 < x/2 := half_pos hx
      exact (not_lt_of_ge (hxm (x/2) hx')) (hdm hx' hx (half_lt_self hx))
    have horigin (x : ℝ) (hx : 0 < x) : derivZeroPlus W ≤ (D x : EReal) := by
      apply liminf_le_of_frequently_le'
      refine Eventually.frequently ?_
      filter_upwards [Ioo_mem_nhdsGT hx] with y hy
      exact EReal.coe_le_coe_iff.mpr (hdm.monotoneOn hy.1 hx hy.2.le)
    have hcs : cstar W = 0 := by rw [cstar, if_neg hEmpty, if_pos horigin]
    have hc : classicalBarrier W = 0 := by simp [classicalBarrier,hcs]
    rw [hcs,hc]
    exact ⟨by simp,by intro x hx h; linarith,hf⟩
private theorem curvatureFromLaplaceMixture (μ : Measure ℝ) [IsFiniteMeasure μ] (A α : ℝ) (W : ℝ → ℝ)
    (hA : 0 < A) (hα : 0 < α)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    (∀ x > 0, 0 < iteratedDeriv 3 W x) ∧ cstar W < ⊤ ∧
    (∀ x, 0 < x → x < classicalBarrier W → iteratedDeriv 2 W x < 0) ∧
    (∀ x > classicalBarrier W, 0 < iteratedDeriv 2 W x) := by
  obtain ⟨hf,hd⟩ := laplaceMixtureCurve μ A α W hW
  have h3 (x : ℝ) (hx : 0 < x) : 0 < iteratedDeriv 3 W x := by
    rw [hf 3 x hx]
    have hp : 0 ≤ ∫ t in Ioi (0 : ℝ), t^3*Real.exp (-x*t) ∂μ := by
      apply setIntegral_nonneg measurableSet_Ioi
      intro t ht
      exact mul_nonneg (pow_nonneg (show 0 ≤ t from le_of_lt ht) _) (Real.exp_pos _).le
    simp only [show (-1:ℝ)^3 = -1 by norm_num, neg_one_mul, sub_neg_eq_add]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hA (pow_pos hα 3)) (Real.exp_pos _)) hp
  let M (x : ℝ) := ∫ t in Ioi (0 : ℝ), t^2*Real.exp (-x*t) ∂μ
  have hMle (x : ℝ) (hx : 1 ≤ x) : M x ≤ M 1 := by
    refine setIntegral_mono_on (laplaceMixtureDerivative μ 2 x (zero_lt_one.trans_le hx)).2
      (laplaceMixtureDerivative μ 2 1 zero_lt_one).2 measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hx) ht'.le)) (pow_nonneg ht'.le _)
  have he : Tendsto (fun x : ℝ => A*α^2*Real.exp (α*x)) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hA (pow_pos hα 2))
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hα tendsto_id))
  have hevent : ∀ᶠ x in atTop, 0 < iteratedDeriv 2 W x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_atTop.1 he (M 1+1)] with x hx hxe
    rw [hf 2 x (zero_lt_one.trans_le hx)]
    simp only [show (-1:ℝ)^2 = 1 by norm_num, one_mul]
    change 0 < A*α^2*Real.exp (α*x)-M x
    linarith [hMle x hx]
  exact ⟨h3,curvatureBarrierShape W (fun x hx => by simpa only [iteratedDeriv_one] using hd 1 x hx)
    (hd 2) h3 hevent⟩
private theorem originSlopeFromLocalMonotonicity (W : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hc : ContinuousOn W (Ici 0))
    (hd : ∀ x > 0, DifferentiableAt ℝ W x)
    (hm : MonotoneOn (deriv W) (Ioo 0 a) ∨ AntitoneOn (deriv W) (Ioo 0 a)) :
    derivZeroPlus W = rightSlopeZero W := by
  let D (x : ℝ) : EReal := ((deriv W x : ℝ) : EReal)
  let S (x : ℝ) : EReal := (((W x-W 0)/x : ℝ) : EReal)
  have hb : (Ioo 0 a).Nonempty := ⟨a/2,half_pos ha,half_lt_self ha⟩
  have hlim : ∃ c : EReal, Tendsto D (𝓝[>] (0:ℝ)) (𝓝 c) := by
    rcases hm with hm | hm
    · have hDm : MonotoneOn D (Ioo 0 a) := fun _ hx _ hy hxy => EReal.coe_le_coe_iff.mpr (hm hx hy hxy)
      exact ⟨_,MonotoneOn.tendsto_nhdsWithin_Ioo_right hb hDm (OrderBot.bddBelow _)⟩
    · have hDm : AntitoneOn D (Ioo 0 a) := fun _ hx _ hy hxy => EReal.coe_le_coe_iff.mpr (hm hx hy hxy)
      exact ⟨_,AntitoneOn.tendsto_nhdsWithin_Ioo_right hb hDm (OrderTop.bddAbove _)⟩
  obtain ⟨L,hL⟩ := hlim
  have hM (x : ℝ) (hx : 0 < x) : ∃ ξ ∈ Ioo 0 x, deriv W ξ = (W x-W 0)/x := by
    have H := exists_deriv_eq_slope W hx (hc.mono Icc_subset_Ici_self)
      (fun y hy => (hd y hy.1).differentiableWithinAt)
    simpa only [sub_zero] using H
  choose ξ hξ hξD using hM
  let η (x : ℝ) := if hp : 0 < x then ξ x hp else 0
  have hη (x : ℝ) (hx : 0 < x) : η x ∈ Ioo 0 x := by simpa [η,hx] using hξ x hx
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have ht0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have htη : Tendsto η (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact squeeze_zero' (hp.mono fun x hx => (hη x hx).1.le)
        (hp.mono fun x hx => (hη x hx).2.le) ht0
    · exact hp.mono fun x hx => (hη x hx).1
  have hs : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    apply (hL.comp htη).congr'
    filter_upwards [hp] with x hx
    simpa [D,S,η,hx,Function.comp_apply] using hξD x hx
  exact hL.liminf_eq.trans hs.liminf_eq.symm
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    (∃ μ : Measure ℝ, ScaleMixture L q W μ) ∧
    (∃ μ : Measure ℝ, ScaleMixture L (q+r) V μ) ∧
    ContDiffOn ℝ ⊤ W (Ioi 0) ∧ ContDiffOn ℝ ⊤ V (Ioi 0) ∧
    derivZeroPlus W = rightSlopeZero W ∧
    (∀ x > 0, 0 < iteratedDeriv 3 W x) ∧
    cstar W < ⊤ ∧
    (∀ x, 0 < x → x < classicalBarrier W → iteratedDeriv 2 W x < 0) ∧
    (∀ x > classicalBarrier W, 0 < iteratedDeriv 2 W x) := by
  obtain ⟨hα,hRoot,hDom⟩ := Bridges.positive_root_and_scale_transform_domain L hL q hq
  obtain ⟨hβ,hRoot',hDom'⟩ := Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  obtain ⟨hδ,μ,hμ,_,_⟩ := cmScaleMixture L q hq W hW hcm hα hRoot.1.2
    (fun s hs => (hDom s (hα.trans hs).le).1 hs)
  obtain ⟨_,ν,hν,_,_⟩ := cmScaleMixture L (q+r) (add_pos hq hr) V hV hcm hβ hRoot'.1.2
    (fun s hs => (hDom' s (hβ.trans hs).le).1 hs)
  let A := (deriv L.ψ (phi L q))⁻¹
  let B := (deriv L.ψ (phi L (q+r)))⁻¹
  let α := phi L q
  let β := phi L (q+r)
  letI : IsFiniteMeasure μ := hμ.1
  letI : IsFiniteMeasure ν := hν.1
  have hμ' (x : ℝ) (hx : 0 < x) :
      W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ := by
    rw [hμ.2.2 x hx]; dsimp [A,α]; ring
  have hν' (x : ℝ) (hx : 0 < x) :
      V x = B*Real.exp (β*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂ν := by
    rw [hν.2.2 x hx]; dsimp [B,β]; ring
  have hWA := laplaceMixtureAnalytic μ A α W hμ'
  have hVA := laplaceMixtureAnalytic ν B β V hν'
  obtain ⟨h3,hcfin,hcl,hcr⟩ := curvatureFromLaplaceMixture μ A α W (inv_pos.mpr hδ) hα hμ'
  have hd := (laplaceMixtureCurve μ A α W hμ').2
  have hDD (x : ℝ) (hx : 0 < x) : HasDerivAt (deriv W) (iteratedDeriv 2 W x) x := by simpa only [iteratedDeriv_one] using hd 1 x hx
  have hDiff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ W x := by simpa only [iteratedDeriv_zero] using (hd 0 x hx).differentiableAt
  let c := classicalBarrier W
  have h0 : derivZeroPlus W = rightSlopeZero W := by
    have hD (a : ℝ) : ContinuousOn (deriv W) (Ioo 0 a) :=
      fun x hx => (hDD x hx.1).continuousAt.continuousWithinAt
    by_cases hc : 0 < c
    · apply originSlopeFromLocalMonotonicity W c hc hW.2.2.1 hDiff
      refine Or.inr ((strictAntiOn_of_deriv_neg (convex_Ioo 0 c) (hD c) ?_).antitoneOn)
      intro x hx; rw [interior_Ioo] at hx; rw [(hDD x hx.1).deriv]; exact hcl x hx.1 hx.2
    · have hcz : c = 0 := le_antisymm (le_of_not_gt hc) ENNReal.toReal_nonneg
      apply originSlopeFromLocalMonotonicity W 1 zero_lt_one hW.2.2.1 hDiff
      refine Or.inl ((strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (hD 1) ?_).monotoneOn)
      intro x hx; rw [interior_Ioo] at hx; rw [(hDD x hx.1).deriv]
      apply hcr
      change c < x
      simpa only [hcz] using hx.1
  exact ⟨⟨μ,hμ⟩,⟨ν,hν⟩,hWA,hVA,h0,h3,hcfin,hcl,hcr⟩
