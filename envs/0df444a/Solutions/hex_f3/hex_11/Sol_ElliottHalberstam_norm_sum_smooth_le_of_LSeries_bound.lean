-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_smooth_le_of_LSeries_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:53.536347+00:00
-- url     : https://prove2.me/submissions/6feaedbb-d3c5-4351-9673-25d3504e20be

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel
import Theorems.hex_92.hex_2a.Thm_ElliottHalberstam_norm_perronKernel_le
import Theorems.hex_a5.hex_0c.Thm_ElliottHalberstam_integral_cpow_mul_perronKernel

section
open MeasureTheory Complex Real Set Filter FourierTransform

namespace ElliottHalberstam

theorem measurable_perronKernel (c : ℝ) : Measurable (perronKernel c) := by
  unfold perronKernel
  fun_prop

theorem integrable_perronKernel {c : ℝ} (hc : 1 ≤ c) : Integrable (perronKernel c) :=
  Integrable.mono' ((integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul 4)
    (measurable_perronKernel c).aestronglyMeasurable
    (Eventually.of_forall (norm_perronKernel_le hc))

end ElliottHalberstam
end

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam
theorem solution {b : ℕ → ℂ} {c y : ℝ} (hc : 1 ≤ c) (hy : 0 < y)
    (hb : LSeriesSummable b c) {G : ℝ → ℝ} (hG : Integrable G)
    (hbound : ∀ ξ : ℝ, ‖LSeries b ((c : ℂ) + 2 * π * ξ * I)‖ * ‖perronKernel c ξ‖ ≤ G ξ) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, b n * ((1 - n / y : ℝ) : ℂ)‖ ≤ y ^ c * ∫ ξ, G ξ := by
  set s : ℝ → ℂ := fun ξ ↦ (c : ℂ) + 2 * π * ξ * I with hs
  have hsre : ∀ ξ, (s ξ).re = c := fun ξ ↦ by simp [hs]
  set F : ℕ → ℝ → ℂ := fun n ξ ↦ LSeries.term b (s ξ) n * ((y : ℂ) ^ (s ξ) * perronKernel c ξ)
    with hF
  have hK := integrable_perronKernel hc
  have hynorm : ∀ ξ, ‖(y : ℂ) ^ (s ξ)‖ = y ^ c := fun ξ ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hsre]
  have htermnorm : ∀ n ξ, ‖LSeries.term b (s ξ) n‖ = ‖LSeries.term b c n‖ := fun n ξ ↦ by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsre, Complex.ofReal_re]
  have hFnorm : ∀ n ξ, ‖F n ξ‖ = ‖LSeries.term b c n‖ * (y ^ c * ‖perronKernel c ξ‖) := fun n ξ ↦ by
    rw [hF]; simp only; rw [norm_mul, norm_mul, htermnorm, hynorm]
  -- the formula for each `n`
  have hFeq : ∀ n : ℕ, n ≠ 0 → ∀ ξ, F n ξ
      = b n * (((y / n : ℝ) : ℂ) ^ (s ξ) * perronKernel c ξ) := by
    intro n hn ξ
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsplit : (y : ℂ) ^ (s ξ) = ((y / n : ℝ) : ℂ) ^ (s ξ) * ((n : ℝ) : ℂ) ^ (s ξ) := by
      rw [← Complex.mul_cpow_ofReal_nonneg (by positivity) hn0.le, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ hn0.ne']
    have hnne : ((n : ℝ) : ℂ) ^ (s ξ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push_cast
      exact fun h ↦ hn (by exact_mod_cast h.1)
    rw [hF]; simp only
    rw [LSeries.term_def, if_neg hn, hsplit]
    rw [Complex.ofReal_natCast] at hnne ⊢
    field_simp
  have hmeas : ∀ n, AEStronglyMeasurable (F n) := by
    intro n
    refine Measurable.aestronglyMeasurable ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · have : F n = fun ξ ↦ b n * (((y / n : ℝ) : ℂ) ^ (s ξ) * perronKernel c ξ) :=
        funext (hFeq n hn)
      rw [this]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hw : ((y / n : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos hy hn0).ne'
      have hcont : Continuous fun ξ : ℝ ↦ ((y / n : ℝ) : ℂ) ^ (s ξ) :=
        Continuous.const_cpow (by rw [hs]; fun_prop) (Or.inl hw)
      exact measurable_const.mul (hcont.measurable.mul (measurable_perronKernel c))
  have hFint : ∀ n, Integrable (F n) := fun n ↦
    Integrable.mono' ((hK.norm.const_mul (y ^ c)).const_mul ‖LSeries.term b c n‖) (hmeas n)
      (Eventually.of_forall fun ξ ↦ (hFnorm n ξ).le)
  have hFsum : Summable fun n ↦ ∫ ξ, ‖F n ξ‖ := by
    have : (fun n ↦ ∫ ξ, ‖F n ξ‖)
        = fun n ↦ ‖LSeries.term b c n‖ * (y ^ c * ∫ ξ, ‖perronKernel c ξ‖) := by
      funext n
      simp_rw [hFnorm]
      rw [integral_const_mul, integral_const_mul]
    rw [this]
    exact hb.norm.mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hFint hFsum
  have htsum : ∀ ξ, ∑' n, F n ξ = LSeries b (s ξ) * ((y : ℂ) ^ (s ξ) * perronKernel c ξ) :=
    fun ξ ↦ by rw [hF]; simp only; rw [tsum_mul_right, LSeries]
  simp_rw [htsum] at hswap
  have hint : ∀ n, ∫ ξ, F n ξ
      = if n ∈ Finset.Ioc 0 ⌊y⌋₊ then b n * ((1 - n / y : ℝ) : ℂ) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      simp_rw [hFeq n hn]
      rw [integral_const_mul]
      have := integral_cpow_mul_perronKernel hc (div_pos hy hn0)
      simp only [hs] at this ⊢
      rw [this]
      have hiff : 1 ≤ y / n ↔ n ∈ Finset.Ioc 0 ⌊y⌋₊ := by
        rw [le_div_iff₀ hn0, one_mul, Finset.mem_Ioc, Nat.le_floor_iff hy.le]
        exact ⟨fun h ↦ ⟨Nat.pos_of_ne_zero hn, h⟩, fun h ↦ h.2⟩
      by_cases h1 : 1 ≤ y / n
      · rw [if_pos h1, if_pos (hiff.1 h1)]
        congr 2
        field_simp
      · rw [if_neg h1, if_neg (fun h ↦ h1 (hiff.2 h)), mul_zero]
  have hfin : ∑' n, ∫ ξ, F n ξ = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, b n * ((1 - n / y : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊y⌋₊) (fun n hn ↦ by rw [hint, if_neg hn])]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hint, if_pos hn]
  rw [← hfin, hswap, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hG.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, hynorm]
  have := hbound ξ
  have hyc : 0 ≤ y ^ c := (Real.rpow_pos_of_pos hy c).le
  calc ‖LSeries b (s ξ)‖ * (y ^ c * ‖perronKernel c ξ‖)
      = y ^ c * (‖LSeries b (s ξ)‖ * ‖perronKernel c ξ‖) := by ring
    _ ≤ y ^ c * G ξ := mul_le_mul_of_nonneg_left this hyc
