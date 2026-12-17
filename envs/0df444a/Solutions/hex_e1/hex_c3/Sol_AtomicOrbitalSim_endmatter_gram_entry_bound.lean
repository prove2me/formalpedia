-- Prove2me | solution 1 for AtomicOrbitalSim.endmatter_gram_entry_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:18:26.853515+00:00
-- url     : https://prove2.me/submissions/533d79a4-d0d2-4345-ab75-a8c0250c0036

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Theorems.hex_92.hex_fe.Thm_AtomicOrbitalSim_endmatter_pointwise_decay

set_option autoImplicit false

open MeasureTheory

open AtomicOrbitalSim

/-- `∫_{ℝ³} e^{-ζ|x|} dx = 8π/ζ³`, together with integrability. -/
private lemma integral_exp_neg_norm (ζ : ℝ) (hζ : 0 < ζ) :
    Integrable (fun x : E3 => Real.exp (-ζ * ‖x‖)) ∧
      ∫ x : E3, Real.exp (-ζ * ‖x‖) = 8 * Real.pi / ζ ^ 3 := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  -- the radial integral
  have hrad : ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ E3 - 1) • Real.exp (-ζ * y)
      = 2 / ζ ^ 3 := by
    rw [hdim]
    have h1 : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • Real.exp (-ζ * y)
        = ∫ y in Set.Ioi (0 : ℝ), y ^ ((3 : ℝ) - 1) * Real.exp (-(ζ * y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      have : y ^ ((3 : ℝ) - 1) = y ^ (2 : ℕ) := by
        rw [show ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp only [smul_eq_mul, this, neg_mul]
    rw [h1, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hζ]
    have hG : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hG, Real.div_rpow (by norm_num) hζ.le, Real.one_rpow,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hint_rad : IntegrableOn
      (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • Real.exp (-ζ * y)) (Set.Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hrad]
    positivity
  refine ⟨?_, ?_⟩
  · exact (integrable_fun_norm_addHaar (volume : Measure E3)
      (f := fun y : ℝ => Real.exp (-ζ * y))).mpr hint_rad
  · rw [integral_fun_norm_addHaar (volume : Measure E3) (fun y : ℝ => Real.exp (-ζ * y)), hrad,
      hdim]
    have hball : (volume : Measure E3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
      rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
      simp only [ENNReal.ofReal_one, one_pow, one_mul]
      rw [ENNReal.toReal_ofReal (by positivity)]
    rw [hball, nsmul_eq_mul, smul_eq_mul]
    field_simp
    push_cast
    ring

/-- Pointwise: `e^{-ζ|a-x|} e^{-ζ|b-x|} ≤ e^{-ζ|a-b|/2} e^{-ζ|x-m|}` with `m` the midpoint. -/
private lemma pointwise_bound (a b x : E3) (ζ : ℝ) (hζ : 0 < ζ) :
    Real.exp (-ζ * ‖a - x‖) * Real.exp (-ζ * ‖b - x‖) ≤
      Real.exp (-ζ * ‖a - b‖ / 2) * Real.exp (-ζ * ‖x - (1 / 2 : ℝ) • (a + b)‖) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : ‖a - b‖ ≤ ‖a - x‖ + ‖b - x‖ := by
    calc ‖a - b‖ ≤ ‖a - x‖ + ‖x - b‖ := norm_sub_le_norm_sub_add_norm_sub a x b
      _ = ‖a - x‖ + ‖b - x‖ := by rw [norm_sub_rev x b]
  have h2 : 2 * ‖x - (1 / 2 : ℝ) • (a + b)‖ ≤ ‖a - x‖ + ‖b - x‖ := by
    have e : x - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • ((x - a) + (x - b)) := by module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := norm_add_le (x - a) (x - b)
    rw [norm_sub_rev x a, norm_sub_rev x b] at this
    linarith
  nlinarith [h1, h2, hζ]

theorem solution (a b : E3) (β ζ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ)
    (f g : E3 → ℝ) (hf : MemLp f 2) (hg : MemLp g 2)
    (hfd : HasDecay f a β ζ) (hgd : HasDecay g b β ζ) :
    |∫ x, f x * g x| ≤
        β ^ 2 * ∫ x, Real.exp (-ζ * ‖a - x‖) * Real.exp (-ζ * ‖b - x‖) ∧
      β ^ 2 * ∫ x, Real.exp (-ζ * ‖a - x‖) * Real.exp (-ζ * ‖b - x‖) ≤
        8 * Real.pi * β ^ 2 / ζ ^ 3 * Real.exp (-ζ * ‖a - b‖ / 2) := by
  obtain ⟨hI0, hval⟩ := integral_exp_neg_norm ζ hζ
  set m : E3 := (1 / 2 : ℝ) • (a + b) with hm
  set h : E3 → ℝ := fun x => Real.exp (-ζ * ‖a - x‖) * Real.exp (-ζ * ‖b - x‖) with hh
  -- the dominating function and its integral
  have hIm : Integrable (fun x : E3 => Real.exp (-ζ * ‖x - m‖)) :=
    hI0.comp_sub_right m
  have hIm_val : ∫ x : E3, Real.exp (-ζ * ‖x - m‖) = 8 * Real.pi / ζ ^ 3 := by
    rw [integral_sub_right_eq_self (fun x : E3 => Real.exp (-ζ * ‖x‖)) m, hval]
  have hdom : Integrable (fun x : E3 => Real.exp (-ζ * ‖a - b‖ / 2) * Real.exp (-ζ * ‖x - m‖)) :=
    hIm.const_mul _
  have hcont : Continuous h := by
    simp only [hh]
    fun_prop
  have hhint : Integrable h := by
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pointwise_bound a b x ζ hζ
  refine ⟨?_, ?_⟩
  · -- part 1
    have hae : ∀ᵐ x : E3 ∂volume, ‖f x * g x‖ ≤ β ^ 2 * h x := by
      have hna : ∀ᵐ x : E3 ∂volume, x ≠ a := by
        rw [ae_iff]
        simp
      have hnb : ∀ᵐ x : E3 ∂volume, x ≠ b := by
        rw [ae_iff]
        simp
      filter_upwards [hna, hnb] with x hxa hxb
      have hfx := endmatter_pointwise_decay a β ζ hβ hζ f hf hfd x hxa
      have hgx := endmatter_pointwise_decay b β ζ hβ hζ g hg hgd x hxb
      rw [norm_sub_rev x a] at hfx
      rw [norm_sub_rev x b] at hgx
      rw [Real.norm_eq_abs, abs_mul]
      simp only [hh]
      calc |f x| * |g x| ≤ (β * Real.exp (-ζ * ‖a - x‖)) * (β * Real.exp (-ζ * ‖b - x‖)) :=
            mul_le_mul hfx hgx (abs_nonneg _) (by positivity)
        _ = β ^ 2 * (Real.exp (-ζ * ‖a - x‖) * Real.exp (-ζ * ‖b - x‖)) := by ring
    have := norm_integral_le_of_norm_le (hhint.const_mul (β ^ 2)) hae
    rw [Real.norm_eq_abs, integral_const_mul] at this
    exact this
  · -- part 2
    have hmono : ∫ x, h x ≤ ∫ x, Real.exp (-ζ * ‖a - b‖ / 2) * Real.exp (-ζ * ‖x - m‖) :=
      integral_mono hhint hdom (fun x => pointwise_bound a b x ζ hζ)
    rw [integral_const_mul, hIm_val] at hmono
    calc β ^ 2 * ∫ x, h x ≤ β ^ 2 * (Real.exp (-ζ * ‖a - b‖ / 2) * (8 * Real.pi / ζ ^ 3)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 8 * Real.pi * β ^ 2 / ζ ^ 3 * Real.exp (-ζ * ‖a - b‖ / 2) := by ring
