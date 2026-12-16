-- Prove2me | solution 1 for FiniteEnergyPlane.enorm_pow_four_le_lintegral_ball
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:24:50.80713+00:00
-- url     : https://prove2.me/submissions/89dfa1ca-4b48-4d05-965a-93fe78f8a3ed

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Theorems.hex_65.hex_bf.Thm_JHolomorphic_enorm_sub_le_of_contDiffOn_ball
import Mathlib.Analysis.MeanInequalitiesPow



namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

theorem enorm_pow_four_le_lintegral_ball_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ g : ℂ → E, ContDiffOn ℝ 1 g (ball c r) →
      ∀ z ∈ ball c r, ENNReal.ofReal (r ^ 2) * ‖g z‖ₑ ^ 4 ≤
        ENNReal.ofReal C * ((∫⁻ y in ball c r, ‖g y‖ₑ ^ 4) +
          ENNReal.ofReal (r ^ 4) * ∫⁻ y in ball c r, ‖fderiv ℝ g y‖ₑ ^ 4) := by
  obtain ⟨C₁, hC₁⟩ := JHolomorphic.enorm_sub_le_of_contDiffOn_ball (E := E) 4 (by norm_num)
  set D := max C₁ 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  refine ⟨8 + 32 * D ^ 4, by positivity, fun c r hr g hg z hz => ?_⟩
  set X := ∫⁻ y in ball c r, ‖g y‖ₑ ^ 4 with hX
  set Y := ∫⁻ y in ball c r, ‖fderiv ℝ g y‖ₑ ^ 4 with hY
  set Rr := ENNReal.ofReal r with hRr
  set E4 := eLpNorm (fderiv ℝ g) (ENNReal.ofReal 4) (volume.restrict (ball c r)) with hE4
  have hEY : E4 ^ 4 = Y := by
    have h4 : ENNReal.ofReal 4 = ((4 : NNReal) : ℝ≥0∞) := by simp
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict (ball c r))
      (f := fderiv ℝ g) (p := 4) (by norm_num)
    rw [hE4, h4]
    have e1 : ((4 : NNReal) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [e1, ENNReal.rpow_natCast] at this
    rw [this, hY]
    congr 1
    funext y
    rw [ENNReal.rpow_natCast]
  set K := ENNReal.ofReal (D * r ^ (1 / 2 : ℝ)) * E4 with hK
  have hK4 : K ^ 4 = ENNReal.ofReal D ^ 4 * Rr ^ 2 * Y := by
    rw [hK, mul_pow, hEY, ← ENNReal.ofReal_pow (by positivity), mul_pow,
      ← Real.rpow_natCast (r ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hr.le]
    norm_num
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hD0, hRr,
      ← ENNReal.ofReal_pow hr.le]
  have hpt : ∀ y ∈ ball c r, ‖g z‖ₑ ≤ ‖g y‖ₑ + K := by
    intro y hy
    have h1 := hC₁ c r hr g hg z hz y hy
    have h2 : ENNReal.ofReal (C₁ * r ^ (1 - 2 / (4 : ℝ))) ≤ ENNReal.ofReal (D * r ^ (1 / 2 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      norm_num
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc ‖g z‖ₑ = ‖(g z - g y) + g y‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖g z - g y‖ₑ + ‖g y‖ₑ := enorm_add_le _ _
      _ ≤ K + ‖g y‖ₑ := by
          gcongr
          exact h1.trans (by rw [hK]; gcongr)
      _ = ‖g y‖ₑ + K := add_comm _ _
  have hp4 : ∀ a b : ℝ≥0∞, (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    intro a b
    have := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 4) (by norm_num)
    have e1 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [e1, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast] at this
    have e2 : (2 : ℝ≥0∞) ^ (((4 : ℕ) : ℝ) - 1) = 8 := by
      have : ((4 : ℕ) : ℝ) - 1 = ((3 : ℕ) : ℝ) := by norm_num
      rw [this, ENNReal.rpow_natCast]; norm_num
    rwa [e2] at this
  have hint : ‖g z‖ₑ ^ 4 * volume (ball c r) ≤ 8 * (X + K ^ 4 * volume (ball c r)) := by
    rw [← setLIntegral_const]
    calc ∫⁻ _ in ball c r, ‖g z‖ₑ ^ 4
        ≤ ∫⁻ y in ball c r, 8 * (‖g y‖ₑ ^ 4 + K ^ 4) := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          exact (pow_le_pow_left₀ bot_le (hpt y hy) 4).trans (hp4 _ _)
      _ = 8 * (X + K ^ 4 * volume (ball c r)) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const,
            setLIntegral_const]
  rw [Complex.volume_ball] at hint
  have hπ1 : (1 : ℝ≥0∞) ≤ (NNReal.pi : ℝ≥0∞) := by
    have : (1 : NNReal) ≤ NNReal.pi := by
      rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]; linarith [Real.two_le_pi]
    exact_mod_cast this
  have hπ4 : (NNReal.pi : ℝ≥0∞) ≤ 4 := by
    have : NNReal.pi ≤ (4 : NNReal) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_real_pi]; norm_num; linarith [Real.pi_le_four]
    exact_mod_cast this
  have hC : ENNReal.ofReal (8 + 32 * D ^ 4) = 8 + 32 * ENNReal.ofReal D ^ 4 := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow hD0]
    norm_num
  rw [hC, ENNReal.ofReal_pow hr.le, ENNReal.ofReal_pow hr.le]
  calc Rr ^ 2 * ‖g z‖ₑ ^ 4 ≤ ‖g z‖ₑ ^ 4 * (Rr ^ 2 * NNReal.pi) := by
        rw [mul_comm]; gcongr; exact le_mul_of_one_le_right bot_le hπ1
    _ ≤ 8 * (X + K ^ 4 * (Rr ^ 2 * NNReal.pi)) := hint
    _ ≤ 8 * (X + K ^ 4 * (Rr ^ 2 * 4)) := by gcongr
    _ = 8 * X + 32 * ENNReal.ofReal D ^ 4 * (Rr ^ 4 * Y) := by rw [hK4]; ring
    _ ≤ (8 + 32 * ENNReal.ofReal D ^ 4) * (X + Rr ^ 4 * Y) := by
        rw [add_mul, mul_add, mul_add]
        gcongr
        · exact le_add_right le_rfl
        · exact le_add_left le_rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ g : ℂ → E, ContDiffOn ℝ 1 g (ball c r) →
      ∀ z ∈ ball c r, ENNReal.ofReal (r ^ 2) * ‖g z‖ₑ ^ 4 ≤
        ENNReal.ofReal C * ((∫⁻ y in ball c r, ‖g y‖ₑ ^ 4) +
          ENNReal.ofReal (r ^ 4) * ∫⁻ y in ball c r, ‖fderiv ℝ g y‖ₑ ^ 4) :=
  FiniteEnergyPlane.enorm_pow_four_le_lintegral_ball_aux
