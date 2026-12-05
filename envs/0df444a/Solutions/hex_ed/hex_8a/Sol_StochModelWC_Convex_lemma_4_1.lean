-- Prove2me | solution 1 for StochModelWC.Convex.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T12:25:47.775636+00:00
-- url     : https://prove2.me/submissions/1bfe8fa4-124d-40da-99fa-54a2d53d54dc

import Mathlib
import Definitions.hex_32.hex_63.Def_StochModelWC_ModelBased_Basic
import Definitions.hex_36.hex_05.Def_StochModelWC_ModelBased_AssumptionB

open MeasureTheory Filter Topology

namespace StochModelWCLemma41

lemma sq_identity {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (a b : ℝ) (hab : a + b = 1) :
    a * ‖x - (a • x + b • y)‖ ^ 2 + b * ‖y - (a • x + b • y)‖ ^ 2
      = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm x y]
  ring

lemma mean_le_L {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Lfun : Ω → ℝ) (L : ℝ) (hm : Measurable Lfun) (h0 : ∀ ξ, 0 ≤ Lfun ξ)
    (h2 : Integrable (fun ξ => Lfun ξ ^ 2) P) (hle : Real.sqrt (∫ ξ, Lfun ξ ^ 2 ∂P) ≤ L) :
    Integrable Lfun P ∧ ∫ ξ, Lfun ξ ∂P ≤ L := by
  have hmem : MemLp Lfun 2 P := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 h2
  refine ⟨hmem.integrable one_le_two, ?_⟩
  have hv := ProbabilityTheory.variance_nonneg Lfun P
  rw [ProbabilityTheory.variance_eq_sub hmem] at hv
  have hm0 : 0 ≤ ∫ ξ, Lfun ξ ∂P := integral_nonneg h0
  have : ∫ ξ, Lfun ξ ∂P ≤ Real.sqrt (∫ ξ, Lfun ξ ^ 2 ∂P) := by
    apply Real.le_sqrt_of_sq_le
    simpa [Pi.pow_apply] using hv
  linarith

end StochModelWCLemma41

open StochModelWCLemma41 in
theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U D : Set (EuclideanSpace ℝ (Fin d))) (f r : EuclideanSpace ℝ (Fin d) → ℝ)
    (model : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (τ η L : ℝ) (Lfun : Ω → ℝ)
    (hD : D.Nonempty) (hf : LocallyLipschitz f)
    (hB : StochModelWC.ModelBased.AssumptionB P U D f r model τ η L Lfun) :
    StochModelWC.ModelBased.IsWeaklyConvexOn D (τ + η) (fun y => f y + r y) ∧
      ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ L * ‖x - y‖ := by
  obtain ⟨hUo, hUc, hDU, hmeas, hint, hdiag, hacc, hwc, hLm, hL0, hL2, hLle, hlip⟩ := hB
  -- integrated accuracy: E f_z(x) ≤ f x + τ/2 ‖x - z‖²
  have accI : ∀ z ∈ U, ∀ x ∈ U, ∫ ξ, model z x ξ ∂P ≤ f x + τ / 2 * ‖x - z‖ ^ 2 := by
    intro z hz x hx
    have h := hacc z hz x hx
    rw [integral_sub (hint z hz x hx) (integrable_const _)] at h
    simp at h
    linarith
  constructor
  · obtain ⟨x0, hx0⟩ := hD
    have hDc : Convex ℝ D := by
      obtain ⟨ξ, hξ⟩ := (hwc x0 (hDU hx0)).exists
      exact hξ.1
    refine ⟨hDc, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz : a • x + b • y ∈ D := hDc hx hy ha hb hab
    set z := a • x + b • y with hzdef
    have hzU := hDU hz
    set K : ℝ := a * (r x + η / 2 * ‖x‖ ^ 2) + b * (r y + η / 2 * ‖y‖ ^ 2)
      - (r z + η / 2 * ‖z‖ ^ 2) with hK
    have key : ∀ᵐ ξ ∂P, model z z ξ - (a * model z x ξ + b * model z y ξ) ≤ K := by
      filter_upwards [hwc z hzU] with ξ hξ
      have := hξ.2 hx hy ha hb hab
      simp only [smul_eq_mul] at this
      rw [hK]
      linarith
    have hI : ∫ ξ, (model z z ξ - (a * model z x ξ + b * model z y ξ)) ∂P ≤ ∫ _ξ, K ∂P :=
      integral_mono_ae (((hint z hzU z hzU).sub
      (((hint z hzU x (hDU hx)).const_mul a).add ((hint z hzU y (hDU hy)).const_mul b))))
      (integrable_const K) key
    have hsum : Integrable (fun ξ => a * model z x ξ + b * model z y ξ) P :=
      ((hint z hzU x (hDU hx)).const_mul a).add ((hint z hzU y (hDU hy)).const_mul b)
    rw [integral_sub (hint z hzU z hzU) hsum,
      integral_add ((hint z hzU x (hDU hx)).const_mul a) ((hint z hzU y (hDU hy)).const_mul b),
      integral_const_mul, integral_const_mul, hdiag z hzU] at hI
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hI
    have h1 := mul_le_mul_of_nonneg_left (accI z hzU x (hDU hx)) ha
    have h2 := mul_le_mul_of_nonneg_left (accI z hzU y (hDU hy)) hb
    have hid := sq_identity x y a b hab
    rw [← hzdef] at hid
    simp only [smul_eq_mul]
    have e1 : a * (τ / 2 * ‖x - z‖ ^ 2) + b * (τ / 2 * ‖y - z‖ ^ 2)
        = τ / 2 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖z‖ ^ 2) := by
      rw [← hid]; ring
    nlinarith [e1, h1, h2, hI]
  · obtain ⟨hLint, hmL⟩ := mean_le_L P Lfun L hLm hL0 hL2 hLle
    set m := ∫ ξ, Lfun ξ ∂P with hm
    have hm0 : 0 ≤ m := integral_nonneg hL0
    have step : ∀ u ∈ U, ∀ v ∈ U, f u - f v ≤ m * ‖u - v‖ + τ / 2 * ‖u - v‖ ^ 2 := by
      intro u hu v hv
      have h : ∫ ξ, (model u u ξ - model u v ξ) ∂P ≤ ∫ ξ, Lfun ξ * ‖u - v‖ ∂P :=
        integral_mono_ae ((hint u hu u hu).sub (hint u hu v hv))
        (hLint.mul_const ‖u - v‖)
        (by filter_upwards [hlip u hu] with ξ hξ using hξ v hv)
      rw [integral_sub (hint u hu u hu) (hint u hu v hv), hdiag u hu, integral_mul_const] at h
      have h' := accI u hu v hv
      rw [norm_sub_rev v u] at h'
      linarith
    have one_side : ∀ x ∈ U, ∀ y ∈ U, f x - f y ≤ m * ‖x - y‖ := by
      intro x hx y hy
      have hk : ∀ k : ℕ, 0 < k → f x - f y ≤ m * ‖x - y‖ + |τ| / 2 * ‖x - y‖ ^ 2 / k := by
        intro k hk
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
        set p : ℕ → EuclideanSpace ℝ (Fin d) := fun i => x + ((i : ℝ) / k) • (y - x) with hp
        have hpU : ∀ i, i ≤ k → p i ∈ U := by
          intro i hi
          apply hUc.add_smul_sub_mem hx hy
          refine ⟨by positivity, ?_⟩
          rw [div_le_one hkpos]; exact_mod_cast hi
        have hdist : ∀ i, ‖p i - p (i + 1)‖ = ‖x - y‖ / k := by
          intro i
          simp only [hp]
          have : x + ((i : ℝ) / k) • (y - x) - (x + (((i + 1 : ℕ) : ℝ) / k) • (y - x))
              = ((1 : ℝ) / k) • (x - y) := by
            push_cast
            rw [show x - y = -(y - x) by abel]
            module
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          ring
        have hp0 : p 0 = x := by simp [hp]
        have hpk : p k = y := by simp [hp, hkpos.ne']
        have tel : f x - f y = ∑ i ∈ Finset.range k, (f (p i) - f (p (i + 1))) := by
          rw [Finset.sum_range_sub' (fun i => f (p i)), hp0, hpk]
        rw [tel]
        calc ∑ i ∈ Finset.range k, (f (p i) - f (p (i + 1)))
            ≤ ∑ i ∈ Finset.range k, (m * (‖x - y‖ / k) + |τ| / 2 * (‖x - y‖ / k) ^ 2) := by
              apply Finset.sum_le_sum
              intro i hi
              have hi' := Finset.mem_range.1 hi
              have := step (p i) (hpU i hi'.le) (p (i + 1)) (hpU (i + 1) hi')
              rw [hdist] at this
              have : τ / 2 * (‖x - y‖ / k) ^ 2 ≤ |τ| / 2 * (‖x - y‖ / k) ^ 2 := by
                gcongr; exact le_abs_self τ
              linarith
          _ = m * ‖x - y‖ + |τ| / 2 * ‖x - y‖ ^ 2 / k := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp
      by_contra hcon
      push Not at hcon
      set g := f x - f y - m * ‖x - y‖
      have hg : 0 < g := by simp only [g]; linarith
      obtain ⟨k, hk'⟩ := exists_nat_gt (|τ| / 2 * ‖x - y‖ ^ 2 / g)
      have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk'
      have := hk k (by exact_mod_cast hkpos)
      have : |τ| / 2 * ‖x - y‖ ^ 2 / k < g := by
        rw [div_lt_iff₀ hkpos]
        rw [div_lt_iff₀ hg] at hk'
        linarith
      linarith
    intro x hx y hy
    rw [abs_le]
    have h1 := one_side x hx y hy
    have h2 := one_side y hy x hx
    rw [norm_sub_rev] at h2
    have hn := norm_nonneg (x - y)
    constructor <;> nlinarith
