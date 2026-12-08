-- Prove2me | solution 1 for ObsArrivalPricing.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:23:22.296785+00:00
-- url     : https://prove2.me/submissions/214f87e4-7bf2-4a0c-896e-58f7e8a7899e

import Mathlib
import Definitions.hex_02.hex_4d.Def_ObsArrivalPricing_PeriodicPolicy
import Theorems.hex_2f.hex_c0.Thm_ObsArrivalPricing_lemma_1
import Theorems.hex_7b.hex_37.Thm_ObsArrivalPricing_lemma_2
import Theorems.hex_0c.hex_93.Thm_ObsArrivalPricing_proposition_3

open MeasureTheory Set Filter Topology ObsArrivalPricing
open scoped ENNReal

private lemma toIocMod_of_mem_Ioc {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : x ∈ Ioc 0 p) :
    toIocMod hp 0 x = x := by
  have hm := toIocMod_mem_Ioc hp 0 x
  simp only [zero_add] at hm
  have heq := toIocMod_add_toIocDiv_zsmul hp 0 x
  simp only [zsmul_eq_mul] at heq
  set d : ℤ := toIocDiv hp 0 x
  have hd_lt : (d : ℝ) < 1 := by
    have : (d : ℝ) * p < 1 * p := by linarith [hm.1, hx.2]
    exact lt_of_mul_lt_mul_right this hp.le
  have hd_gt : (-1 : ℝ) < (d : ℝ) := by
    have : (-1 : ℝ) * p < (d : ℝ) * p := by linarith [hm.2, hx.1]
    exact lt_of_mul_lt_mul_right this hp.le
  have hd0 : d = 0 := by
    have h1 : d < 1 := by exact_mod_cast hd_lt
    have h2 : -1 < d := by exact_mod_cast hd_gt
    omega
  simp only [hd0, Int.cast_zero, zero_mul, add_zero] at heq
  exact heq

private lemma measurable_phase {T : ℝ} (hT : 0 < T) : Measurable (phase T) := by
  have hp : 0 < 2 * T := mul_pos two_pos hT
  have hEq : phase T = toIocMod hp 0 := by
    ext x
    simp [phase, hT]
  rw [hEq]
  intro U hU
  have heq : toIocMod hp 0 ⁻¹' U =
      ⋃ n : ℤ, Ioc ((n : ℝ) * (2 * T)) (((n : ℝ) + 1) * (2 * T)) ∩
        (fun x => x - (n : ℝ) * (2 * T)) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_Ioc]
    constructor
    · intro hx
      refine ⟨toIocDiv hp 0 x, ?_, ?_⟩
      · have hm := toIocMod_mem_Ioc hp 0 x
        simp only [zero_add] at hm
        have hsum := toIocMod_add_toIocDiv_zsmul hp 0 x
        simp only [zsmul_eq_mul] at hsum
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      · have hsum := toIocMod_add_toIocDiv_zsmul hp 0 x
        simp only [zsmul_eq_mul] at hsum
        have hsub : x - (toIocDiv hp 0 x : ℝ) * (2 * T) = toIocMod hp 0 x := by linarith
        rwa [hsub]
    · rintro ⟨n, ⟨h1, h2⟩, hxU⟩
      have hmem : x - (n : ℝ) * (2 * T) ∈ Ioc 0 (2 * T) := ⟨by linarith, by linarith⟩
      have hx_eq : x = (x - (n : ℝ) * (2 * T)) + n • (2 * T) := by simp only [zsmul_eq_mul]; ring
      rw [hx_eq, toIocMod_add_zsmul, toIocMod_of_mem_Ioc hp hmem]
      exact hxU
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_Ioc.inter ((measurable_id.sub measurable_const) hU)

theorem solution (I : ProblemInstance) (hδ : 0 < I.δ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {p : ℝ → ℝ} (hp : IsAdmissible I.vbar p) {τ : ℝ} (hτ : 0 ≤ τ) :
    ENNReal.ofReal ((1 - c) / (2 * Real.log (1 / c)) * Real.exp (-I.δ * τ)) *
        Rev0 I.F I.δ I.μ p ≤
      RuoTau I.F I.δ I.μ p (Real.log (1 / c) / I.δ) τ +
        ENNReal.ofReal ((1 - c) / (2 * Real.log (1 / c)) * c * Real.exp (-I.δ * τ)) *
          R0 I.vbar I.F I.δ I.μ := by
  have hc0 : 0 < c := hc.1
  have hc1 : c < 1 := hc.2
  have hlog_pos : 0 < Real.log (1 / c) := Real.log_pos ((one_lt_div hc0).mpr hc1)
  set T : ℝ := Real.log (1 / c) / I.δ with hT_def
  have hT : 0 < T := div_pos hlog_pos hδ
  have hexp_T : Real.exp (-I.δ * T) = c := by
    have h1 : -I.δ * T = Real.log c := by
      rw [hT_def]
      field_simp [hδ.ne']
      rw [Real.log_div one_ne_zero hc0.ne', Real.log_one, zero_sub, neg_neg]
    rw [h1, Real.exp_log hc0]
  -- Define the block weight function g(s) = 1_{s ≤ T} · exp(-δ (τ + (T - s)))
  set g : ℝ → ℝ≥0∞ :=
    (Iic T).indicator (fun s => ENNReal.ofReal (Real.exp (-I.δ * (τ + (T - s))))) with hg_def
  have hg_meas : Measurable g := by
    apply Measurable.indicator _ measurableSet_Iic
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (by fun_prop))
  have hph_meas : Measurable (fun t0 : ℝ => phase T (τ + t0)) :=
    (measurable_phase hT).comp (measurable_const.add measurable_id)
  -- Step 1: Pointwise lower bound for every t0 ∈ [0, 2T] via Lemma 2
  have hpt : ∀ t0 ∈ Icc (0 : ℝ) (2 * T),
      g (phase T (τ + t0)) * RevUpTo I.F I.δ I.μ p T ≤
        ∫⁻ v, ENNReal.ofReal (rev I.δ I.μ (shiftedPolicy p T t0) τ v) ∂I.F := by
    intro t0 ht0
    by_cases hblock : phase T (τ + t0) ≤ T
    · simp only [hg_def, indicator_of_mem (mem_Iic.mpr hblock)]
      unfold RevUpTo
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro v
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (lemma_2 I hT ht0.1 hp v hτ hblock)
    · simp only [hg_def, indicator_of_notMem (show phase T (τ + t0) ∉ Iic T from hblock),
        zero_mul]
      exact zero_le
  -- Step 2: Integrate over t0 ∈ [0, 2T] and apply Proposition 3
  have hint_g :
      (∫⁻ s in Ioc 0 (2 * T), g s) =
        ENNReal.ofReal ((1 - c) / I.δ * Real.exp (-I.δ * τ)) := by
    rw [hg_def, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic T ∩ Ioc (0 : ℝ) (2 * T) = Ioc 0 T := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [hset]
    set f : ℝ → ℝ := fun s => Real.exp (-I.δ * (τ + (T - s))) with hf_def
    have hf_cont : Continuous f := Real.continuous_exp.comp (by fun_prop)
    have hf_int : IntegrableOn f (Ioc 0 T) volume := hf_cont.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ => Real.exp_nonneg _)]
    congr 1
    rw [← intervalIntegral.integral_of_le hT.le]
    set F : ℝ → ℝ := fun s => Real.exp (-I.δ * (τ + (T - s))) / I.δ with hF_def
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt F (f s) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ => -I.δ * (τ + (T - x))) I.δ s := by
        have hsub : HasDerivAt (fun x : ℝ => T - x) (0 - 1) s :=
          (hasDerivAt_const s T).sub (hasDerivAt_id s)
        have hadd : HasDerivAt (fun x : ℝ => τ + (T - x)) (0 + (0 - 1)) s :=
          (hasDerivAt_const s τ).add hsub
        have hmul : HasDerivAt (fun x : ℝ => -I.δ * (τ + (T - x))) (-I.δ * (0 + (0 - 1))) s :=
          hadd.const_mul (-I.δ)
        have hval : -I.δ * (0 + (0 - 1)) = I.δ := by ring
        rwa [hval] at hmul
      have h2 := (h1.exp).div_const I.δ
      simpa [F, f, hδ.ne'] using h2
    have hf_iint : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_iint]
    simp only [F, sub_self, add_zero, sub_zero]
    have hsplit : Real.exp (-I.δ * (τ + T)) = Real.exp (-I.δ * τ) * c := by
      rw [mul_add, Real.exp_add, hexp_T]
    rw [hsplit]
    field_simp [hδ.ne']
  have hRuo_ge :
      ENNReal.ofReal ((1 - c) / (2 * Real.log (1 / c)) * Real.exp (-I.δ * τ)) *
          RevUpTo I.F I.δ I.μ p T ≤
        RuoTau I.F I.δ I.μ p T τ := by
    have hmeas_comp : Measurable (fun t0 : ℝ => g (phase T (τ + t0))) := hg_meas.comp hph_meas
    have hstep :
        (∫⁻ t0 in Icc 0 (2 * T), g (phase T (τ + t0))) * RevUpTo I.F I.δ I.μ p T ≤
          ∫⁻ t0 in Icc 0 (2 * T),
            ∫⁻ v, ENNReal.ofReal (rev I.δ I.μ (shiftedPolicy p T t0) τ v) ∂I.F := by
      rw [← lintegral_mul_const _ hmeas_comp]
      exact setLIntegral_mono' measurableSet_Icc hpt
    have hmap :
        (∫⁻ t0 in Icc 0 (2 * T), g (phase T (τ + t0))) = ∫⁻ s in Ioc 0 (2 * T), g s := by
      rw [← proposition_3 hT τ, lintegral_map hg_meas hph_meas]
    rw [hmap, hint_g] at hstep
    unfold RuoTau
    have hcoeff_eq :
        ENNReal.ofReal (1 / (2 * T)) * ENNReal.ofReal ((1 - c) / I.δ * Real.exp (-I.δ * τ)) =
          ENNReal.ofReal ((1 - c) / (2 * Real.log (1 / c)) * Real.exp (-I.δ * τ)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hT_def]
      field_simp [hδ.ne', hlog_pos.ne']
    calc ENNReal.ofReal ((1 - c) / (2 * Real.log (1 / c)) * Real.exp (-I.δ * τ)) *
            RevUpTo I.F I.δ I.μ p T
        = ENNReal.ofReal (1 / (2 * T)) *
            (ENNReal.ofReal ((1 - c) / I.δ * Real.exp (-I.δ * τ)) *
              RevUpTo I.F I.δ I.μ p T) := by
          rw [← mul_assoc, hcoeff_eq]
      _ ≤ ENNReal.ofReal (1 / (2 * T)) *
            ∫⁻ t0 in Icc 0 (2 * T),
              ∫⁻ v, ENNReal.ofReal (rev I.δ I.μ (shiftedPolicy p T t0) τ v) ∂I.F :=
          mul_le_mul_right hstep _
  -- Step 3: Combine with Lemma 1
  set α : ℝ := (1 - c) / (2 * Real.log (1 / c)) * Real.exp (-I.δ * τ) with hα_def
  have hα_nn : 0 ≤ α := by positivity
  have hlem1 := lemma_1 I hδ hc hp
  have hmul := mul_le_mul_right hlem1 (ENNReal.ofReal α)
  rw [mul_add] at hmul
  have hαc : ENNReal.ofReal α * ENNReal.ofReal c =
      ENNReal.ofReal ((1 - c) / (2 * Real.log (1 / c)) * c * Real.exp (-I.δ * τ)) := by
    rw [← ENNReal.ofReal_mul hα_nn]
    congr 1
    rw [hα_def]
    ring
  calc ENNReal.ofReal α * Rev0 I.F I.δ I.μ p
      ≤ ENNReal.ofReal α * RevUpTo I.F I.δ I.μ p T +
          ENNReal.ofReal α * (ENNReal.ofReal c * R0 I.vbar I.F I.δ I.μ) := hmul
    _ = ENNReal.ofReal α * RevUpTo I.F I.δ I.μ p T +
          ENNReal.ofReal ((1 - c) / (2 * Real.log (1 / c)) * c * Real.exp (-I.δ * τ)) *
            R0 I.vbar I.F I.δ I.μ := by
        rw [← mul_assoc, hαc]
    _ ≤ RuoTau I.F I.δ I.μ p T τ +
          ENNReal.ofReal ((1 - c) / (2 * Real.log (1 / c)) * c * Real.exp (-I.δ * τ)) *
            R0 I.vbar I.F I.δ I.μ :=
        add_le_add_left hRuo_ge _
