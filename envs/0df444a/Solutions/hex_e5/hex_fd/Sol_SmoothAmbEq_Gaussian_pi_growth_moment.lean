-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.pi_growth_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:00:12.382507+00:00
-- url     : https://prove2.me/submissions/6d2fe547-bf06-4d7e-8a76-2adf3147b6ce

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

open SmoothAmbEq.Gaussian

lemma add_rpow_le_two {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hm : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h1 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (by positivity) hm hp
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)] at h1
  have h2 : max a b ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]
  have h3 : (0 : ℝ) ≤ 2 ^ p := by positivity
  nlinarith

lemma exp_abs_le (p β : ℝ) : Real.exp (p * |β|) ≤ Real.exp (p ^ 2 / 4) * Real.exp (β ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [sq_nonneg (|β| - p / 2), sq_abs β]

theorem solution (M : Model) (π : Strategy) (C : ℝ) (hC : 0 < C)
    (hπ : ∀ t ∈ Ico 0 M.T, ∀ x β : ℝ,
      |π t x β| ≤ C * (1 + |β| + Real.sqrt (Real.log (1 + |x|))))
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ C₃ > (0 : ℝ), ∀ t ∈ Ico 0 M.T, ∀ x β : ℝ,
      |π t x β| ^ p ≤ C₃ * (Real.exp (β ^ 2) + |x| ^ (p / 2)) := by
  refine ⟨2 ^ p * C ^ p * (Real.exp (p ^ 2 / 4) + 1), by positivity, ?_⟩
  intro t ht x β
  have hb1 : 1 + |β| ≤ Real.exp |β| := by linarith [Real.add_one_le_exp |β|]
  have hlog : Real.log (1 + |x|) ≤ |x| := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + |x| by positivity)
    linarith
  have hsq : Real.sqrt (Real.log (1 + |x|)) ≤ |x| ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hlog
  set a := C * Real.exp |β| with ha
  set b := C * |x| ^ (1 / 2 : ℝ) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have h1 : |π t x β| ≤ a + b := by
    have := hπ t ht x β
    rw [ha, hb]; nlinarith
  have h2 : |π t x β| ^ p ≤ (a + b) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp
  have h3 := add_rpow_le_two ha0 hb0 hp
  have hap : a ^ p = C ^ p * Real.exp (p * |β|) := by
    rw [ha, Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm |β| p]
  have hbp : b ^ p = C ^ p * |x| ^ (p / 2) := by
    rw [hb, Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (abs_nonneg x)]
    congr 2; ring
  have he := exp_abs_le p β
  have hCp : 0 ≤ C ^ p := by positivity
  have h2p : 0 ≤ (2 : ℝ) ^ p := by positivity
  have hxp : 0 ≤ |x| ^ (p / 2) := by positivity
  have hE : 0 ≤ Real.exp (β ^ 2) := (Real.exp_pos _).le
  have hE4 : 1 ≤ Real.exp (p ^ 2 / 4) := Real.one_le_exp (by positivity)
  calc |π t x β| ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := h2.trans h3
    _ = 2 ^ p * C ^ p * (Real.exp (p * |β|) + |x| ^ (p / 2)) := by rw [hap, hbp]; ring
    _ ≤ 2 ^ p * C ^ p * (Real.exp (p ^ 2 / 4) * Real.exp (β ^ 2) + |x| ^ (p / 2)) := by
        gcongr
    _ ≤ 2 ^ p * C ^ p * (Real.exp (p ^ 2 / 4) + 1) * (Real.exp (β ^ 2) + |x| ^ (p / 2)) := by
        have h22 : 0 ≤ 2 ^ p * C ^ p := by positivity
        rw [mul_assoc (2 ^ p * C ^ p)]
        apply mul_le_mul_of_nonneg_left _ h22
        nlinarith [mul_nonneg (sub_nonneg.2 hE4) hxp]

