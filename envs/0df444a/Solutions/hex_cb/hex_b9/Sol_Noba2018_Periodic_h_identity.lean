-- Prove2me | solution 1 for Noba2018.Periodic.h_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:03:25.109214+00:00
-- url     : https://prove2.me/submissions/bbace021-9351-4303-b6c5-5c51cc866d1a

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

private theorem weightedJets (μ : Measure ℝ) [IsFiniteMeasure μ] (A α θ : ℝ)
    (W : ℝ → ℝ) (hθ : α < θ) (hθ' : 0 < θ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    ∀ n : ℕ, (∀ b > 0, IntegrableOn
      (fun y => Real.exp (-θ*y)*iteratedDeriv n W y) (Ioi b)) ∧
      Tendsto (fun y => Real.exp (-θ*y)*iteratedDeriv n W y) atTop (𝓝 0) := by
  obtain ⟨hf,hd⟩ := laplaceMixtureCurve μ A α W hW
  intro n
  let M (y : ℝ) := ∫ t in Ioi (0 : ℝ), t^n*Real.exp (-y*t) ∂μ
  let B (b y : ℝ) := |A*α^n| *Real.exp (-(θ-α)*y)+M b*Real.exp (-θ*y)
  have he (y : ℝ) : Real.exp (-θ*y)*Real.exp (α*y) = Real.exp (-(θ-α)*y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm0 (y : ℝ) : 0 ≤ M y := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (pow_nonneg (show 0 ≤ t from le_of_lt ht) _) (Real.exp_pos _).le
  have hm (b y : ℝ) (hb : 0 < b) (hy : b ≤ y) : M y ≤ M b := by
    refine setIntegral_mono_on (laplaceMixtureDerivative μ n y (hb.trans_le hy)).2
      (laplaceMixtureDerivative μ n b hb).2 measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hy) ht'.le)) (pow_nonneg ht'.le _)
  have hbound (b y : ℝ) (hb : 0 < b) (hy : b ≤ y) :
      ‖Real.exp (-θ*y)*iteratedDeriv n W y‖ ≤ B b y := by
    rw [hf n y (hb.trans_le hy),norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    change Real.exp (-θ*y)*‖A*α^n*Real.exp (α*y)-(-1)^n*M y‖ ≤ _
    calc
      _ ≤ Real.exp (-θ*y)*(‖A*α^n*Real.exp (α*y)‖+‖(-1)^n*M y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ = |A*α^n| *Real.exp (-(θ-α)*y) + M y*Real.exp (-θ*y) := by
        have hN1 : ‖A*α^n*Real.exp (α*y)‖ = |A*α^n| *Real.exp (α*y) := by
          rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs]
        have hN2 : ‖(-1)^n*M y‖ = M y := by
          rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_of_nonneg (hm0 y)]
        rw [hN1,hN2,← he]
        ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (hm b y hb hy) (Real.exp_pos _).le) _
  constructor
  · intro b hb
    have hC : ContinuousOn (fun y : ℝ => Real.exp (-θ*y)*iteratedDeriv n W y) (Ioi b) :=
      (by fun_prop : Continuous (fun y : ℝ => Real.exp (-θ*y))).continuousOn.mul
        (fun y hy => (hd n y (hb.trans hy)).continuousAt.continuousWithinAt)
    have hI : IntegrableOn (B b) (Ioi b) :=
      ((exp_neg_integrableOn_Ioi b (sub_pos.mpr hθ)).const_mul |A*α^n|).add
        ((exp_neg_integrableOn_Ioi b hθ').const_mul (M b))
    apply hI.mono' (hC.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := b))] with y hy
    exact hbound b y hb (show b < y from hy).le
  · have he0 (k : ℝ) (hk : 0 < k) : Tendsto (fun y : ℝ => Real.exp (-k*y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk))
    have hB : Tendsto (B 1) atTop (𝓝 0) := by
      simpa only [B,mul_zero,add_zero] using
        (((he0 (θ-α) (sub_pos.mpr hθ)).const_mul |A*α^n|).add ((he0 θ hθ').const_mul (M 1)))
    apply squeeze_zero_norm' _ hB
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    exact hbound 1 y zero_lt_one hy

private theorem smoothFitCalculus {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W : ℝ → ℝ)
    (hW : ∀ b > 0, HasDerivAt W (deriv W b) b)
    (hdW : ∀ b > 0, HasDerivAt (deriv W) (iteratedDeriv 2 W b) b)
    (hZ : ∀ b > 0, HasDerivAt (Ztilt L q r W) (g L q r W b) b)
    (hI : ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) (Ioi b))
    (hLim : Tendsto (h L q r W) atTop (𝓝 0)) :
    ∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b ∧
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) := by
  let θ := phi L (q+r)
  have hg (b : ℝ) (hb : 0 < b) :
      HasDerivAt (g L q r W) (θ*g L q r W b-r*deriv W b) b :=
    ((hZ b hb).const_mul θ).sub ((hW b hb).const_mul r)
  have hh (b : ℝ) (hb : 0 < b) :
      HasDerivAt (h L q r W) (r*Real.exp (-θ*b)*iteratedDeriv 2 W b) b := by
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-θ*y)) ((-θ)*Real.exp (-θ*b)) b := by
      simpa [id_eq,mul_comm] using (((hasDerivAt_id b).const_mul (-θ)).exp)
    have H := hexp.mul (((hdW b hb).const_mul r).sub ((hg b hb).const_mul θ))
    have HH : HasDerivAt
        (fun y : ℝ => Real.exp (-θ*y)*(r*deriv W y-θ*g L q r W y))
        (((-θ)*Real.exp (-θ*b))*(r*deriv W b-θ*g L q r W b)+
          Real.exp (-θ*b)*(r*iteratedDeriv 2 W b-θ*(θ*g L q r W b-r*deriv W b))) b := H
    have Hcancel :
        ((-θ)*Real.exp (-θ*b))*(r*deriv W b-θ*g L q r W b)+
          Real.exp (-θ*b)*(r*iteratedDeriv 2 W b-θ*(θ*g L q r W b-r*deriv W b)) =
        r*Real.exp (-θ*b)*iteratedDeriv 2 W b := by ring
    rw [Hcancel] at HH
    exact HH
  intro b hb
  refine ⟨hh b hb, ?_⟩
  have hhInt := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y hy => hh y (hb.trans_le hy))
    (show IntegrableOn (fun y => r*Real.exp (-θ*y)*iteratedDeriv 2 W y) (Ioi b) by
      simpa only [θ, IntegrableOn, mul_assoc] using (hI b hb).const_mul r)
    hLim
  simp only [zero_sub] at hhInt
  simp only [mul_assoc, integral_const_mul] at hhInt
  linarith

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    (∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b ∧
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y)) ∧
    Tendsto (h L q r W) atTop (𝓝 0) := by
  obtain ⟨hα,hRoot,hDom⟩ := Bridges.positive_root_and_scale_transform_domain L hL q hq
  obtain ⟨hβ,hRoot',_⟩ := Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  obtain ⟨_,μ,hμ,_,_⟩ := cmScaleMixture L q hq W hW hcm hα hRoot.1.2
    (fun s hs => (hDom s (hα.trans hs).le).1 hs)
  have hlt : phi L q < phi L (q+r) :=
    (hDom _ hβ.le).2 (by rw [hRoot'.1.2]; linarith)
  let θ := phi L (q+r)
  let α := phi L q
  let A := (deriv L.ψ α)⁻¹
  let F (y : ℝ) := Real.exp (-θ*y)*W y
  letI : IsFiniteMeasure μ := hμ.1
  have hMix (x : ℝ) (hx : 0 < x) :
      W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ := by
    rw [hμ.2.2 x hx]; dsimp [A,α]; ring
  have hD := (laplaceMixtureCurve μ A α W hMix).2
  have hwt := weightedJets μ A α θ W hlt hβ hMix
  have hZ := resolvent L hL q r hq hr W V hW hV
  have hZtail (b : ℝ) : Real.exp (-θ*b)*Ztilt L q r W b = r*(∫ z in Ioi b, F z) := by
    have hM : MeasurableEmbedding (fun y : ℝ => y+b) :=
      (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding
    have hMap : (fun y : ℝ => y+b) ⁻¹' Ioi b = Ioi (0 : ℝ) := by ext y; simp
    have hshift : (∫ y in Ioi (0:ℝ), F (y+b)) = ∫ z in Ioi b, F z := by
      rw [← hMap,← hM.setIntegral_map,map_add_right_eq_self]
    rw [← hshift, hZ.2.1 b]
    calc
      _ = r*(Real.exp (-θ*b)*(∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*W (b+y))) := by ring
      _ = _ := by
        rw [← integral_const_mul]
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change Real.exp (-θ*b)*(Real.exp (-θ*y)*W (b+y)) = Real.exp (-θ*(y+b))*W (y+b)
          rw [← mul_assoc,← Real.exp_add,add_comm b y]
          congr 2
          ring
  have hT : Tendsto (fun b => Real.exp (-θ*b)*Ztilt L q r W b) atTop (𝓝 0) := by
    have ht : Tendsto (fun b => ∫ y in Ioi b,F y) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    simpa only [hZtail,mul_zero] using ht.const_mul r
  have h0 := (hwt 0).2
  have h1 := (hwt 1).2
  simp only [iteratedDeriv_zero] at h0
  simp only [iteratedDeriv_one] at h1
  have hLim : Tendsto (h L q r W) atTop (𝓝 0) := by
    have ht := ((h1.const_mul r).sub (hT.const_mul (θ^2))).add (h0.const_mul (θ*r))
    simp only [mul_zero,sub_zero,add_zero] at ht
    apply ht.congr
    intro b
    change r*(Real.exp (-θ*b)*deriv W b)-θ^2*(Real.exp (-θ*b)*Ztilt L q r W b)+
      θ*r*(Real.exp (-θ*b)*W b) = Real.exp (-θ*b)*(r*deriv W b-θ*(θ*Ztilt L q r W b-r*W b))
    ring
  exact ⟨smoothFitCalculus L q r W
    (fun x hx => by simpa only [iteratedDeriv_zero,zero_add,iteratedDeriv_one] using hD 0 x hx)
    (fun x hx => by simpa only [iteratedDeriv_one] using hD 1 x hx)
    hZ.2.2.2.1 (hwt 2).1 hLim,hLim⟩
