-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.finiteImpulseCDFRecurrenceWithSign
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:04:58.829977+00:00
-- url     : https://prove2.me/submissions/3df243c1-6b6d-4c87-be3f-f20a57b9bfb1

import Mathlib.Data.ENNReal.Operations
import Theorems.hex_f2.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseOccupiedCDFAlgebra
import Mathlib.Data.ENNReal.Real

set_option autoImplicit false
open Kyprianou.Ch08.StageB
open scoped ENNReal

/-- Finite nonnegative renewal equations for the two grid occupations can be
moved to real algebra without losing a possible infinity at the type cast. -/
theorem solution (W J : ℝ → ℝ) (x a y d : ℝ) (F₀ F₁ : ℝ≥0∞)
    (hF₀ : F₀ ≠ ⊤) (hF₁ : F₁ ≠ ⊤)
    (hb : 0 < W (a+d)) (hd : W a < W (a+d)) (hr : 0 ≤ W (a-x)) (ha : 0 ≤ W a)
    (hN₀ : 0 ≤ W (a-x) * J (y+d) / W (a+d) - J (max (y-x) 0))
    (hN₁ : 0 ≤ W a * J (y+d) / W (a+d) - J y)
    (h₀ : F₀ = ENNReal.ofReal (W (a-x) * J (y+d) / W (a+d) - J (max (y-x) 0)) +
      ENNReal.ofReal (W (a-x) / W (a+d)) * F₁)
    (h₁ : F₁ = ENNReal.ofReal (W a * J (y+d) / W (a+d) - J y) +
      ENNReal.ofReal (W a / W (a+d)) * F₁) :
    let G := W (a-x) * ((J (y+d) - J y) / (W (a+d) - W a)) - J (max (y-x) 0)
    0 ≤ G ∧ F₀ = ENNReal.ofReal G := by
  intro G
  have hf₀ := congrArg ENNReal.toReal h₀
  have hf₁ := congrArg ENNReal.toReal h₁
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ((ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF₁.lt_top).ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hN₀, ENNReal.toReal_ofReal (div_nonneg hr hb.le)] at hf₀
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ((ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF₁.lt_top).ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hN₁, ENNReal.toReal_ofReal (div_nonneg ha hb.le)] at hf₁
  have he := impulseOccupiedCDFAlgebra W J x a y d F₀.toReal F₁.toReal hb.ne'
    (sub_pos.mpr hd).ne' hf₀ hf₁
  change F₀.toReal = G at he
  exact ⟨he ▸ ENNReal.toReal_nonneg, by rw [← he, ENNReal.ofReal_toReal hF₀]⟩
