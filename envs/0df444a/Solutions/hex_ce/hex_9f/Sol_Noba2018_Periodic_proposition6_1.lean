-- Prove2me | solution 1 for Noba2018.Periodic.proposition6_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:09:51.504793+00:00
-- url     : https://prove2.me/submissions/acff8f1a-fb64-4c45-91b9-49adb657ff1b

import Theorems.hex_3e.hex_51.Thm_Noba2018_Periodic_lemma6_1
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_51.hex_60.Thm_Noba2018_Periodic_resolvent_uniform_limit
import Theorems.hex_b3.hex_8e.Thm_Noba2018_Periodic_zero_classical_barrier_limit
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_2b.hex_19.Thm_Noba2018_Periodic_Bridges_positiveScaleOfRiskModel
import Theorems.hex_98.hex_d6.Thm_Noba2018_Periodic_Bridges_movingBarrierEndpointLimit
import Theorems.hex_72.hex_4c.Thm_Noba2018_Periodic_Bridges_periodic_profile_below_barrier_and_zero_barrier
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem zeroBarrierAssembly (F A B C : ℝ → ℝ) (x w v : ℝ)
    (hF : ∀ᶠ r in atTop, F r = C r*A r+B r)
    (hB : Tendsto B atTop (𝓝 x))
    (hCase : (w = 0 ∧ A =ᶠ[atTop] (fun _ => 0)) ∨
      (w ≠ 0 ∧ Tendsto (fun r => A r/w) atTop (𝓝 1) ∧ Tendsto C atTop (𝓝 v))) :
    Tendsto F atTop (𝓝 (x+w*v)) := by
  rcases hCase with ⟨rfl,hA⟩|⟨hw,hA,hC⟩
  · rw [zero_mul,add_zero]
    apply hB.congr'
    filter_upwards [hF,hA] with r hr hR
    rw [hr,hR,mul_zero,zero_add]
  · have hA' : Tendsto A atTop (𝓝 w) := by
      have H := hA.mul_const w
      rw [one_mul] at H
      exact H.congr' (Eventually.of_forall (fun r => div_mul_cancel₀ _ hw))
    have H := (hC.mul hA').add hB
    rw [mul_comm v w,add_comm] at H
    exact H.congr' (hF.mono (fun _ hr => hr.symm))

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r)) :
    ∀ x ≥ 0, Tendsto
      (fun r => profile L q r W (V r) (candidate L q r W) x)
      atTop (𝓝 (barrierValue W (classicalBarrier W) x)) := by
  let c := classicalBarrier W
  let b (r : ℝ) := candidate L q r W
  let f (r x : ℝ) := profile L q r W (V r) (b r) x
  let A (r b x : ℝ) := W x+r*Noba2018.Periodic.convolution W (V r) b x-r*W b*Wbar (V r) (x-b)-V r (x-b)*g L q r W b/phi L (q+r)
  let B (r y : ℝ) := r*(V r y/(phi L (q+r))^2-Wdouble (V r) y)
  obtain ⟨hDecomp,hUnif,hBpoint⟩ := Noba2018.Periodic.resolvent_uniform_limit L hL q hq W hW hcm V hV
  have hW0 := Bridges.boundedActualOrigin L hL q W hW
  have hW0u := Bridges.unboundedActualOrigin L q hq W hW
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  intro x hx
  by_cases hc0 : c = 0
  · obtain ⟨hB0,hUBV,hBV⟩ := Noba2018.Periodic.zero_classical_barrier_limit L hL q hq
      W hW hcm V hV hc0
    let C (r : ℝ) := r/(phi L (q+r)*(phi L (q+r)-r*W 0))
    have hg (r : ℝ) : g L q r W 0 = phi L (q+r)-r*W 0 := by
      simp [g,Ztilt,AvramDividend.Penalty2015.exponentialScale]
    have hF : ∀ᶠ r in atTop, f r x = C r*A r 0 x+B r x := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      have hh := hDecomp r hr 0 le_rfl x hx
      change profile L q r W (V r) 0 x =
        r*A r 0 x/(phi L (q+r)*g L q r W 0)+B r (x-0) at hh
      change profile L q r W (V r) (b r) x = C r*A r 0 x+B r x
      rw [show b r = 0 from hB0 r hr,hh,hg,sub_zero]
      dsimp only [C]
      ring
    have H := zeroBarrierAssembly
      (fun r => f r x) (fun r => A r 0 x) (fun r => B r x) C x (W 0)
      (divE 1 (derivZeroPlus W)) hF (hBpoint x hx) ?_
    · have hEq : barrierValue W c x = x+W 0*divE 1 (derivZeroPlus W) := by
        have hD (d : EReal) : divE (W 0) d = W 0*divE 1 d := by
          by_cases h : d = ⊤ <;> simp [divE,h,div_eq_mul_inv]
        rw [hc0,barrierValue,if_neg (not_lt_of_ge hx)]
        rcases hx.eq_or_lt with he|hp
        · simp [← he,scaleDeriv,hD]
        · simp [if_neg (not_le_of_gt hp),scaleDeriv,hD]
      change Tendsto (fun r => f r x) atTop (𝓝 (barrierValue W c x))
      rw [hEq]
      exact H
    · by_cases hbv : L.BoundedVariation
      · have hd : 0 < L.drift := lt_of_not_ge (fun hl => hL.1 ⟨hbv,Or.inl hl⟩)
        have hz : W 0 ≠ 0 := by
          rw [hW0 hbv]
          exact div_ne_zero one_ne_zero hd.ne'
        exact Or.inr ⟨hz,(hBV hbv).2.2 x hx,(hBV hbv).2.1⟩
      · refine Or.inl ⟨hW0u hbv,?_⟩
        filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
        exact hUBV hbv r hr x hx
  · have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hBlim : Tendsto b atTop (𝓝 c) := (Noba2018.Periodic.lemma6_1 L hL q hq W hW hcm).2.1
    have hPo (r : ℝ) (hr : 0 < r) := Noba2018.Periodic.proposition4_1 L hL q r hq hr W (V r) hW (hV r hr) hcm
    have hBC : ∀ᶠ r in atTop, b r ≤ c :=
      (eventually_gt_atTop (0:ℝ)).mono (fun r hr => (hPo r hr).2.1)
    have hBP : ∀ᶠ r in atTop, 0 < r ∧ 0 < b r ∧ smoothFit L q r W (b r) := by
      filter_upwards [eventually_gt_atTop (0:ℝ),hBlim.eventually (Ioi_mem_nhds hc')] with r hr hb
      have h := hPo r hr
      have hP : hPositiveAtZero L q r W := by
        by_contra hn
        exact (show 0 < b r from hb).ne' (h.2.2.2 hn).1
      exact ⟨hr,hb,(h.2.2.1 hP).2.2.1⟩
    let α := phi L q
    obtain ⟨hα,hRoot,hDom⟩ := Bridges.positive_root_and_scale_transform_domain L hL q hq
    obtain ⟨hd,μ,hμ,_,_⟩ := cmScaleMixture L q hq W hW hcm hα hRoot.1.2
      (fun a ha => (hDom a (hα.trans ha).le).1 ha)
    letI : IsFiniteMeasure μ := hμ.1
    let a := (deriv L.ψ α)⁻¹
    have hMix (y : ℝ) (hy : 0 < y) : W y = a*Real.exp (α*y) -
        ∫ t in Ioi (0 : ℝ), Real.exp (-y*t) ∂μ := by
      rw [hμ.2.2 y hy]
      simp only [a,α,div_eq_mul_inv,mul_comm]
    obtain ⟨hCurve,hDeriv⟩ := laplaceMixtureCurve μ a α W hMix
    have hDW (y : ℝ) (hy : 0 < y) : 0 < deriv W y := by
      have H := hCurve 1 y hy
      simp only [iteratedDeriv_one,pow_one,neg_one_mul,sub_neg_eq_add] at H
      rw [H]
      have hI : 0 ≤ ∫ t in Ioi (0 : ℝ), t*Real.exp (-y*t) ∂μ :=
        setIntegral_nonneg measurableSet_Ioi (fun t ht =>
          mul_nonneg (show 0 ≤ t from ht.le) (Real.exp_nonneg _))
      exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (inv_pos.mpr hd) hα) (Real.exp_pos _)) hI
    have hFBelow : ∀ᶠ r in atTop, ∀ y ≤ b r, 0 ≤ y → f r y = W y/deriv W (b r) := by
      filter_upwards [hBP] with r hr
      intro y hy _
      obtain ⟨hr,hb,hfit⟩ := hr
      have hConv := (Noba2018.Periodic.resolvent L hL q r hq hr W (V r) hW (hV r hr)).1
      change profile L q r W (V r) (b r) y = W y/deriv W (b r)
      rw [(Noba2018.Periodic.Bridges.periodic_profile_below_barrier_and_zero_barrier L q r W (V r)
        (hV r hr).1 hConv (b r) y).1 hy, ← hfit]
      field_simp [hr.ne',(hDW _ hb).ne']
    have hFAbove : ∀ᶠ r in atTop, ∀ y ≥ b r, f r y = A r (b r) y/deriv W (b r)+B r (y-b r) := by
      filter_upwards [hBP] with r hr
      intro y hy
      obtain ⟨hr,hb,hfit⟩ := hr
      change profile L q r W (V r) (b r) y = _
      have h := hDecomp r hr (b r) hb.le y hy
      change profile L q r W (V r) (b r) y =
        r*A r (b r) y/(phi L (q+r)*g L q r W (b r))+B r (y-b r) at h
      rw [h, ← hfit]
      field_simp [hr.ne',(hDW _ hb).ne']
    have hPair (y : ℝ) (hy : c < y) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ r in atTop, |A r (b r) y/W (b r)-1| < ε ∧ |B r (y-b r)-(y-b r)| < ε := by
      filter_upwards [hUnif (c/2) y (half_pos hc') (half_lt_self hc') hy ε hε,hBC,
        hBlim.eventually (Ioi_mem_nhds (half_lt_self hc'))] with r hR hC hD
      exact hR (b r) ⟨hD.le,hC⟩
    have hR (y : ℝ) (hy : c < y) : Tendsto (fun r => A r (b r) y/W (b r)) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      exact (hPair y hy ε hε).mono (fun _ h => by simpa only [Real.dist_eq] using h.1)
    have hQ (y : ℝ) (hy : c < y) : Tendsto (fun r => B r (y-b r)-(y-b r)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      exact (hPair y hy ε hε).mono (fun _ h => by simpa only [Real.dist_eq,sub_zero] using h.2)
    have hCw := Bridges.positiveScaleOfRiskModel L hL q hq W hW c hc'
    have hCwct : ContinuousAt W c := (hW.2.2.1 c hc).continuousAt (Ici_mem_nhds hc')
    have hCd : ContinuousAt (deriv W) c := by
      simpa only [iteratedDeriv_one] using (hDeriv 1 c hc').continuousAt
    have hWt : Tendsto (fun r => W (b r)) atTop (𝓝 (W c)) := hCwct.tendsto.comp hBlim
    have hDt : Tendsto (fun r => deriv W (b r)) atTop (𝓝 (deriv W c)) := hCd.tendsto.comp hBlim
    have hSd : scaleDeriv W c = ((deriv W c : ℝ) : EReal) := by
      simp [scaleDeriv,hc'.ne']
    change Tendsto (fun r => f r x) atTop (𝓝 (barrierValue W c x))
    rcases lt_trichotomy x c with hxc|he|hcx
    · have hL : Tendsto (fun r => f r x) atTop (𝓝 (W x/deriv W c)) := by
        apply (tendsto_const_nhds.div hDt (hDW c hc').ne').congr'
        filter_upwards [hFBelow,hBlim.eventually (Ioi_mem_nhds hxc)] with r hR hr
        exact (hR x hr.le hx).symm
      have hE : barrierValue W c x = W x/deriv W c := by
        simp [barrierValue,not_lt_of_ge hx,hSd,divE,hxc.le]
      rw [hE]
      exact hL
    · have hAt : ∀ᶠ r in atTop, b r ∈ Icc 0 c := by
        filter_upwards [eventually_gt_atTop (0:ℝ),hBC] with r hr hrc
        exact ⟨(hPo r hr).1,hrc⟩
      obtain ⟨ha,hb⟩ := Bridges.movingBarrierEndpointLimit L hL q hq W hW V hV b c hc' hBlim hAt
      have hL : Tendsto (fun r => f r c) atTop (𝓝 (W c/deriv W c)) := by
        have hSum := (ha.div hDt (hDW c hc').ne').add hb
        rw [add_zero] at hSum
        apply hSum.congr'
        filter_upwards [hFAbove,hBC] with r hR hr
        exact (hR c hr).symm
      rw [he]
      have hE : barrierValue W c c = W c/deriv W c := by
        simp [barrierValue,not_lt_of_ge hc,hSd,divE]
      rw [hE]
      exact hL
    · have hA' : Tendsto (fun r => A r (b r) x) atTop (𝓝 (W c)) := by
        have HH := (hR x hcx).mul hWt
        rw [one_mul] at HH
        apply HH.congr'
        filter_upwards [hWt.eventually (Ioi_mem_nhds hCw)] with r hr
        exact div_mul_cancel₀ _ (show 0 < W (b r) from hr).ne'
      have hB' : Tendsto (fun r => B r (x-b r)) atTop (𝓝 (x-c)) := by
        simpa only [sub_add_cancel,zero_add] using
          (hQ x hcx).add ((tendsto_const_nhds (x := x)).sub hBlim)
      have hL : Tendsto (fun r => f r x) atTop (𝓝 (x-c+W c/deriv W c)) := by
        rw [add_comm]
        apply ((hA'.div hDt (hDW c hc').ne').add hB').congr'
        filter_upwards [hFAbove,hBC] with r hR hr
        exact (hR x (hr.trans hcx.le)).symm
      have hE : barrierValue W c x = x-c+W c/deriv W c := by
        simp [barrierValue,not_lt_of_ge hx,hSd,divE,not_le_of_gt hcx]
      rw [hE]
      exact hL
