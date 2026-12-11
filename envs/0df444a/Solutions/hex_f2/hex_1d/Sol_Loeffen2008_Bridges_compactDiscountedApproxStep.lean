-- Prove2me | solution 1 for Loeffen2008.Bridges.compactDiscountedApproxStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:00:45.855436+00:00
-- url     : https://prove2.me/submissions/16852abf-d1f2-4ded-9e2c-0209f3d214ec

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_64.hex_22.Thm_Renaud2019_Parisian_Bridges_compactTestGeneratorExpansion

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q a b η : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hab : a ≤ b) (hη : 0 ≤ η)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hn : ∀ s, 0 ≤ f s) (hGen : ∀ y ∈ Icc a b, X.generator f y ≤ q*f y+η) :
    let W := fun s : ℝ => ENNReal.ofReal (Real.exp (-(q*s)))
    ∀ ε > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ y ∈ Icc a b, ∀ t ≥ (0:ℝ),
      W (t+h) * (∫⁻ ω, ENNReal.ofReal (f (y+X.X h.toNNReal ω)) ∂P) ≤
        W t * ENNReal.ofReal (f y) + ENNReal.ofReal (h*(η+ε)) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let W := fun s : ℝ => ENNReal.ofReal (Real.exp (-(q*s)))
  obtain ⟨R,hR⟩ := hfc.bddAbove
  obtain ⟨L,hL⟩ := hfc.bddBelow
  let A := max b (max (R+1) (1-L))
  have hA : b ≤ A := le_max_left _ _
  have hb : 0 < b := ha.trans_le hab
  have hfR (x : ℝ) (hx : A ≤ x) : f x = 0 := by
    by_contra HH
    have H := hR (subset_tsupport f (Function.mem_support.mpr HH))
    have BA : R+1 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hfL (x : ℝ) (hx : x ≤ -A) : f x = 0 := by
    by_contra HH
    have H := hL (subset_tsupport f (Function.mem_support.mpr HH))
    have BA : 1-L ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  obtain ⟨M,hM⟩ := hfc.bddAbove_image hf.continuous.continuousOn
  have hF (y : ℝ) : f y ≤ max M 0 := by
    by_cases H : f y = 0
    · simp [H]
    · exact (hM (mem_image_of_mem f (subset_tsupport f (Function.mem_support.mpr H)))).trans (le_max_left _ _)
  change ∀ ε > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ y ∈ Icc a b, ∀ t ≥ (0:ℝ),
      W (t+h) * (∫⁻ ω, ENNReal.ofReal (f (y+X.X h.toNNReal ω)) ∂P) ≤
        W t * ENNReal.ofReal (f y) + ENNReal.ofReal (h*(η+ε))
  intro ε hε
  have hE := Renaud2019.Parisian.Bridges.compactTestGeneratorExpansion X f b A hb hA hf hfL hfR ε hε
  filter_upwards [hE,self_mem_nhdsWithin] with h hh h₀
  have hpos : 0 < h := h₀
  intro y hy t ht
  have hy' : y ∈ Icc (-b) b := ⟨by linarith [hy.1],hy.2⟩
  let F := fun ω => f (y+X.X h.toNNReal ω)
  have hFm : Measurable F := hf.continuous.measurable.comp
    (((X.adapted h.toNNReal).mono (𝓕.le _) le_rfl).const_add y)
  have hFn (ω : Ω) : 0 ≤ F ω := hn _
  have hFi : Integrable F P := (integrable_const (max M 0)).mono' hFm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hFn ω)]; exact hF _)
  have hstep := (abs_le.mp (hh y hy')).2
  have hraw : (∫ ω, F ω ∂P) ≤ (1+q*h)*f y+h*(η+ε) := by
    change (∫ ω, f (y+X.X h.toNNReal ω) ∂P) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (hGen y hy) hpos.le]
  have hD (s : ℝ) (hs : 0 ≤ s) : Real.exp (-(q*s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq hs))
  have hCoeff : Real.exp (-(q*h))*(1+q*h) ≤ 1 := by
    calc
      _ ≤ Real.exp (-(q*h))*Real.exp (q*h) :=
        mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (q*h))
          (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hεh : 0 ≤ h*(η+ε) := mul_nonneg hpos.le (add_nonneg hη hε.le)
  have hd : Real.exp (-(q*h))*(∫ ω, F ω ∂P) ≤ f y+h*(η+ε) := by
    apply (mul_le_mul_of_nonneg_left hraw (Real.exp_pos _).le).trans
    rw [mul_add,← mul_assoc]
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCoeff (hn y))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hD h hpos.le) hεh)
  have HD : W h*(∫⁻ ω, ENNReal.ofReal (F ω) ∂P) ≤ ENNReal.ofReal (f y)+ENNReal.ofReal (h*(η+ε)) := by
    dsimp only [W]
    rw [← ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hFn),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_add (hn y) hεh]
    exact ENNReal.ofReal_le_ofReal hd
  have hWH : W (t+h) = W t*W h := by
    dsimp [W]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  change W (t+h)*(∫⁻ ω, ENNReal.ofReal (F ω) ∂P) ≤ _
  rw [hWH,mul_assoc]
  refine (show W t*(W h*(∫⁻ ω, ENNReal.ofReal (F ω) ∂P)) ≤
      W t*(ENNReal.ofReal (f y)+ENNReal.ofReal (h*(η+ε))) from by gcongr).trans ?_
  rw [mul_add]
  have H : W t ≤ 1 := by simpa [W] using ENNReal.ofReal_le_ofReal (hD t ht)
  gcongr
  simpa only [one_mul] using (show W t*ENNReal.ofReal (h*(η+ε)) ≤ 1*ENNReal.ofReal (h*(η+ε)) from by gcongr)
