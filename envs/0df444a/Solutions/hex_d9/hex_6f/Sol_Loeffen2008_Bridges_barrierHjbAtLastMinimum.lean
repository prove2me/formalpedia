-- Prove2me | solution 1 for Loeffen2008.Bridges.barrierHjbAtLastMinimum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:29:56.995664+00:00
-- url     : https://prove2.me/submissions/e52dbcc9-1b92-4108-9d2d-67dacf6c6af7

import Theorems.hex_97.hex_b7.Thm_Loeffen2008_Bridges_scaleDerivativePositiveAndDivergent
import Theorems.hex_05.hex_8d.Thm_Loeffen2008_Bridges_scaleHarmonicOnPositive
import Theorems.hex_ec.hex_9d.Thm_Loeffen2008_Bridges_smoothJoinAtCommonJets
import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0))))
    : let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
      let a := sSup S
      let v := barrierValue W a
      IsGreatest S a →
      (∀ x : ℝ, a < x → X.GeneratorIntegrable v x ∧ X.generator v x - q*v x ≤ 0) →
      (∀ x ≥ 0, 0 ≤ v x) ∧ ContinuousOn v (Ici 0) ∧ ContDiffOn ℝ 1 v (Ioi 0) ∧
        (¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0)) ∧
        ∀ x > 0, X.GeneratorIntegrable v x ∧
          max (X.generator v x - q*v x) (1-deriv v x) ≤ 0 := by
  dsimp only
  intro ha hAbove
  let S : Set ℝ := {a | 0 ≤ a ∧ ∀ z : ℝ, 0 ≤ z → scaleDeriv W a ≤ scaleDeriv W z}
  let a := sSup S
  let v : ℝ → ℝ := barrierValue W a
  change IsGreatest S a at ha
  change ∀ x : ℝ, a < x → X.GeneratorIntegrable v x ∧ X.generator v x - q*v x ≤ 0 at hAbove
  have ha0 : 0 ≤ a := ha.1.1
  obtain ⟨hpos, _, φ,hφ,hφW⟩ :=
    Loeffen2008.Bridges.scaleDerivativePositiveAndDivergent X hX hcomplete q hq W hW hreg.1
  let k := if scaleDeriv W a = ⊤ then 0 else (scaleDeriv W a).toReal⁻¹
  have hd0 : 0 ≤ scaleDeriv W a := by
    rcases eq_or_lt_of_le ha0 with haZ | haP
    · rw [← haZ]
      simp only [scaleDeriv,if_pos rfl,derivZeroPlus]
      apply le_liminf_of_le (by isBoundedDefault)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact EReal.coe_nonneg.mpr (hpos x hx).le
    · simpa [scaleDeriv,haP.ne'] using (EReal.coe_nonneg.mpr (hpos a haP).le)
  have hk : 0 ≤ k := by
    by_cases h : scaleDeriv W a = ⊤
    · simp [k,h]
    · simpa [k,h] using inv_nonneg.mpr (EReal.toReal_nonneg hd0)
  have hdiv (x : ℝ) : divE (W x) (scaleDeriv W a) = k*W x := by
    by_cases h : scaleDeriv W a = ⊤ <;> simp [divE,k,h,div_eq_mul_inv,mul_comm]
  let L : ℝ → ℝ := fun x => k*W x
  let R : ℝ → ℝ := fun x => x-a+k*W a
  let J := (Iic a).piecewise L R
  have heq : EqOn v J (Ici 0) := by
    intro x hx
    change 0 ≤ x at hx
    by_cases h : x ≤ a
    · simp [v,barrierValue,not_lt_of_ge hx,h,J,Set.piecewise,L,hdiv]
    · simp [v,barrierValue,not_lt_of_ge hx,h,J,Set.piecewise,R,hdiv]
  have heqPos : EqOn v J (Ioi 0) :=
    heq.mono (fun _ hx => mem_Ici.mpr (mem_Ioi.mp hx).le)
  have hR (x : ℝ) : HasDerivAt R 1 x :=
    ((hasDerivAt_id x).sub_const a).add_const (k*W a)
  have hLcont : ContinuousOn L (Ici 0) := continuousOn_const.mul hW.2.2.1
  have hRcont : Continuous R := (continuous_id.sub continuous_const).add continuous_const
  have hJcont : ContinuousOn J (Ici 0) := by
    refine ContinuousOn.piecewise (t := Iic a) ?_ ?_ ?_
    · intro x hx
      have hh : x = a := by simpa [frontier_Iic] using hx.2
      simp [hh,L,R]
    · exact hLcont.mono (fun _ hx => hx.1)
    · exact hRcont.continuousOn
  have hc : ContinuousOn v (Ici 0) := hJcont.congr heq
  have hnon (x : ℝ) (hx : 0 ≤ x) : 0 ≤ v x := by
    rw [heq hx]
    by_cases hh : x ≤ a
    · simpa [J,Set.piecewise,hh,L] using mul_nonneg hk (hW.2.1 x hx)
    · simpa [J,Set.piecewise,hh,R] using
        add_nonneg (sub_nonneg.mpr (lt_of_not_ge hh).le) (mul_nonneg hk (hW.2.1 a ha0))
  have hVAbove (x : ℝ) (hx : a < x) : deriv v x = 1 := by
    have H : v =ᶠ[𝓝 x] R := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have h : a < y := hy
      simp [v,barrierValue,not_lt_of_ge (ha0.trans h.le),h.not_ge,R,hdiv]
    exact ((hR x).congr_of_eventuallyEq H).deriv
  refine ⟨hnon,hc,?_,?_,?_⟩
  rcases eq_or_lt_of_le ha0 with haZ | haP
  · have hEqR : EqOn v R (Ioi 0) := by
      intro x hx
      change 0 < x at hx
      have h : a < x := by rwa [←haZ]
      simp [v,barrierValue,not_lt_of_ge hx.le,h.not_ge,R,hdiv]
    exact (by fun_prop : ContDiffOn ℝ 1 R (Ioi 0)).congr hEqR
  · have hLd : deriv L a = 1 := by
      have H : k = (deriv W a)⁻¹ := by simp [k, scaleDeriv, haP.ne', EReal.coe_ne_top]
      simp [L,deriv_const_mul_field,H,inv_mul_cancel₀ (hpos a haP).ne']
    have hLc : ContDiffOn ℝ 1 L (Ioi 0) := contDiffOn_const.mul hreg.1
    have hRc : ContDiffOn ℝ 1 R (Ioi 0) := by fun_prop
    have hJoin := Loeffen2008.Bridges.smoothJoinAtCommonJets L R a hLc hRc (by simp [L,R])
      (hLd.trans (hR a).deriv.symm)
    exact hJoin.1.congr heqPos
  · intro hnBV
    rcases eq_or_lt_of_le ha0 with haZ | haP
    · have hEqR : EqOn v R (Ioi 0) := by
        intro x hx
        change 0 < x at hx
        have h : a < x := by rwa [←haZ]
        simp [v,barrierValue,not_lt_of_ge hx.le,h.not_ge,R,hdiv]
      exact (by fun_prop : ContDiffOn ℝ 2 R (Ioi 0)).congr hEqR
    · have hmin : IsLocalMin (deriv W) a := by
        filter_upwards [Ioi_mem_nhds haP] with x hx
        change 0 < x at hx
        have hint := ha.1.2 x hx.le
        simpa [scaleDeriv,haP.ne',hx.ne',EReal.coe_le_coe_iff] using hint
      have hLd : deriv L a = 1 := by
        have H : k = (deriv W a)⁻¹ := by simp [k, scaleDeriv, haP.ne', EReal.coe_ne_top]
        simp [L,deriv_const_mul_field,H,inv_mul_cancel₀ (hpos a haP).ne']
      have hL2 : ContDiffOn ℝ 2 L (Ioi 0) := contDiffOn_const.mul (hreg.2 hnBV)
      have hR2 : ContDiffOn ℝ 2 R (Ioi 0) := by fun_prop
      have h2 : deriv (deriv L) a = deriv (deriv R) a := by
        have E : deriv R = fun _ => 1 := funext (fun z => (hR z).deriv)
        rw [E,deriv_const]
        simp only [L,deriv_const_mul_field',deriv_const_mul_field,hmin.deriv_eq_zero,mul_zero]
      have hJoin := Loeffen2008.Bridges.smoothJoinAtCommonJets L R a
        (hL2.of_le (by norm_num)) (hR2.of_le (by norm_num)) (by simp [L,R])
        (hLd.trans (hR a).deriv.symm)
      exact (hJoin.2.2 ⟨hL2,hR2,h2⟩).1.congr heqPos
  · intro x hx
    by_cases hax : a < x
    · obtain ⟨hI,hG⟩ := hAbove x hax
      exact ⟨hI,max_le hG (by rw [hVAbove x hax]; exact sub_nonpos.mpr le_rfl)⟩
    have hxa : x ≤ a := le_of_not_gt hax
    have haP : 0 < a := hx.trans_le hxa
    have H : k = (deriv W a)⁻¹ := by simp [k,scaleDeriv,haP.ne',EReal.coe_ne_top]
    have hLd : deriv L a = 1 := by
      simp [L,deriv_const_mul_field,H,inv_mul_cancel₀ (hpos a haP).ne']
    have hL1 : ContDiffOn ℝ 1 L (Ioi 0) := contDiffOn_const.mul hreg.1
    have hR1 : ContDiffOn ℝ 1 R (Ioi 0) := by fun_prop
    have hJoin := Loeffen2008.Bridges.smoothJoinAtCommonJets L R a hL1 hR1
      (by simp [L,R]) (hLd.trans (hR a).deriv.symm)
    have hNear : v =ᶠ[𝓝 x] J := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact heq (mem_Ici.mpr hz.le)
    have hD : deriv v x = k*deriv W x := by
      rw [hNear.deriv_eq, hJoin.2.1 x hx]
      simp [Set.piecewise,hxa,L,deriv_const_mul_field]
    have hDmin : 1 ≤ deriv v x := by
      rw [hD,H,← div_eq_inv_mul]
      apply (le_div_iff₀ (hpos a haP)).mpr
      simpa [scaleDeriv,haP.ne',hx.ne',EReal.coe_le_coe_iff] using (ha.1.2 x hx.le)
    have hval : v x = k*W x := by
      simp [v,barrierValue,not_lt_of_ge hx.le,hxa,hdiv]
    have hJump (z : ℝ) (hz : z < 0) : v (x+z) = k*W (x+z) := by
      by_cases hy : x+z < 0
      · simp [v,barrierValue,hy,hW.1 _ hy]
      · simp [v,barrierValue,hy,show x+z ≤ a by linarith,hdiv]
    have hJet2 : X.σ^2 / 2 * iteratedDeriv 2 v x =
        k*(X.σ^2 / 2 * iteratedDeriv 2 W x) := by
      by_cases hb : X.BoundedVariation
      · simp [hb.1]
      have hmin : IsLocalMin (deriv W) a := by
        filter_upwards [Ioi_mem_nhds haP] with y hy
        change 0 < y at hy
        simpa [scaleDeriv,haP.ne',hy.ne',EReal.coe_le_coe_iff] using (ha.1.2 y hy.le)
      have hL2 : ContDiffOn ℝ 2 L (Ioi 0) := contDiffOn_const.mul (hreg.2 hb)
      have hR2 : ContDiffOn ℝ 2 R (Ioi 0) := by fun_prop
      have h2 : deriv (deriv L) a = deriv (deriv R) a := by
        have E : deriv R = fun _ => 1 := funext (fun z => (hR z).deriv)
        rw [E,deriv_const]
        simp only [L,deriv_const_mul_field',deriv_const_mul_field,hmin.deriv_eq_zero,mul_zero]
      rw [hNear.iteratedDeriv_eq, (hJoin.2.2 ⟨hL2,hR2,h2⟩).2 x hx]
      simp [Set.piecewise,hxa,L,iteratedDeriv_const_mul_field]
      ring
    obtain ⟨hWI,hWG⟩ := Loeffen2008.Bridges.scaleHarmonicOnPositive
      X hX hcomplete q hq W hW hreg x hx
    have hEqI : SpectrallyNegativeLevy.generatorIntegrand v x =ᵐ[X.ν.restrict (Iio (0:ℝ))]
        fun z => k * SpectrallyNegativeLevy.generatorIntegrand W x z := by
      filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz
      unfold SpectrallyNegativeLevy.generatorIntegrand
      rw [hJump z hz,hval,hD]
      ring
    have hI : X.GeneratorIntegrable v x := (hWI.const_mul k).congr hEqI.symm
    have hG : X.generator v x - q*v x = 0 := by
      unfold SpectrallyNegativeLevy.generator
      rw [hJet2,hD,hval,integral_congr_ae hEqI,integral_const_mul]
      calc
        _ = k * (X.generator W x-q*W x) := by
          unfold SpectrallyNegativeLevy.generator
          ring
        _ = 0 := by rw [hWG,mul_zero]
    exact ⟨hI,max_le hG.le (sub_nonpos.mpr hDmin)⟩
