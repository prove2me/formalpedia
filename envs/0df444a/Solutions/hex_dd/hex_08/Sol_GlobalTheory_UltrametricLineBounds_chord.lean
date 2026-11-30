-- Prove2me | solution 1 for GlobalTheory.UltrametricLineBounds.chord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:12:20.531313+00:00
-- url     : https://prove2.me/submissions/e6c60623-e975-4a0b-842d-e46b2ee19991

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Theorems.hex_bc.hex_b6.Thm_GlobalTheory_UltrametricLineBounds_mul_le
import Theorems.hex_05.hex_02.Thm_GlobalTheory_UltrametricLineBounds_coord_bounds
import Theorems.hex_68.hex_4b.Thm_GlobalTheory_UltrametricLineBounds_line_bounds
import Theorems.hex_aa.hex_db.Thm_GlobalTheory_UltrametricLineBounds_third_point

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricLineBounds
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.UltrametricLineBounds
theorem _root_.solution {A B x₁ x₂ y₁ y₂ l : K} {M : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hM : 1 < M) (hx₁ : M ≤ ‖x₁‖) (hx₂ : M ≤ ‖x₂‖)
    (c₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (c₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (hl : (x₁ ≠ x₂ ∧ l * (x₁ - x₂) = y₁ - y₂) ∨
      (x₁ = x₂ ∧ y₁ = y₂ ∧ 2 * y₁ ≠ 0 ∧ l * (2 * y₁) = 3 * x₁ ^ 2 + A)) :
    M ≤ ‖l ^ 2 - x₁ - x₂‖ ∧
      ‖(l ^ 2 - x₁ - x₂) / (-(l * (l ^ 2 - x₁ - x₂ - x₁) + y₁)) - x₁ / y₁ - x₂ / y₂‖ ≤ M⁻¹ := by
  have hM0 : 0 < M := by linarith
  have hMi : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
  have hMi0 : 0 ≤ M⁻¹ := by positivity
  have hs : √(M⁻¹) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hMi
  have hss : √(M⁻¹) * √(M⁻¹) = M⁻¹ := Real.mul_self_sqrt hMi0
  obtain ⟨hy₁, hz₁, hw₁⟩ := coord_bounds hA hB hM hx₁ c₁
  obtain ⟨hy₂, hz₂, hw₂⟩ := coord_bounds hA hB hM hx₂ c₂
  obtain ⟨n, hD0, hnD, hn, hm⟩ := line_bounds hA hB hs hz₁ hz₂ hw₁ hw₂
  rw [hss] at hn
  have hmm := mul_le hm hm
  rw [hss] at hmm
  have d₁ : 1 / y₁ = (x₁ / y₁) ^ 3 + A * (x₁ / y₁) * (1 / y₁) ^ 2 + B * (1 / y₁) ^ 3 := by
    field_simp
    linear_combination c₁
  have d₂ : 1 / y₂ = (x₂ / y₂) ^ 3 + A * (x₂ / y₂) * (1 / y₂) ^ 2 + B * (1 / y₂) ^ 3 := by
    field_simp
    linear_combination c₂
  have p₁ : x₁ / y₁ * y₁ = x₁ := div_mul_cancel₀ _ hy₁
  have p₂ : x₂ / y₂ * y₂ = x₂ := div_mul_cancel₀ _ hy₂
  have q₁ : 1 / y₁ * y₁ = 1 := div_mul_cancel₀ _ hy₁
  have q₂ : 1 / y₂ * y₂ = 1 := div_mul_cancel₀ _ hy₂
  have hslope : 1 / y₂ - 1 / y₁ = n * (x₂ / y₂ - x₁ / y₁) := by
    apply mul_right_cancel₀ hD0
    linear_combination d₂ - d₁ - (x₂ / y₂ - x₁ / y₁) * hnD
  obtain ⟨m, hmdef⟩ : ∃ m, m = 1 / y₁ - n * (x₁ / y₁) := ⟨_, rfl⟩
  rw [← hmdef] at hmm
  have l₁ : m * y₁ + n * x₁ = 1 := by
    linear_combination y₁ * hmdef + q₁ - n * p₁
  have l₂ : m * y₂ + n * x₂ = 1 := by
    linear_combination y₂ * hmdef - y₂ * hslope + q₂ - n * p₂
  have hline : y₂ = l * (x₂ - x₁) + y₁ := by
    rcases hl with ⟨_, h⟩ | ⟨h, h', _⟩
    · linear_combination h
    · rw [h, h']
      ring
  have hml : m ≠ 0 ∧ l * m = -n := by
    rcases hl with ⟨hne, h⟩ | ⟨h, h', h2, hl⟩
    · have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
      constructor
      · rintro rfl
        apply hsub
        linear_combination x₁ * l₂ * (-1) + x₂ * l₁
      · apply mul_right_cancel₀ hsub
        linear_combination m * h + l₁ - l₂
    · subst h h'
      have hmD : m * (1 - A * (x₁ / y₁ * (1 / y₁ + 1 / y₁)) -
          B * (1 / y₁ * (1 / y₁) + 1 / y₁ * (1 / y₁) + 1 / y₁ * (1 / y₁))) = -2 * (1 / y₁) := by
        rw [hmdef]
        linear_combination 3 * d₁ - (x₁ / y₁) * hnD
      have hlw : l * 2 = (3 * x₁ ^ 2 + A) / y₁ := by
        rw [eq_div_iff hy₁]
        linear_combination hl
      constructor
      · rintro rfl
        apply h2
        linear_combination y₁ ^ 2 * hmD - 2 * y₁ * q₁
      · apply mul_right_cancel₀ hD0
        linear_combination l * hmD + hnD - (1 / y₁) * hlw
  obtain ⟨hm0, hlm⟩ := hml
  have hα : A - 2 * l * (y₁ - l * x₁) =
      x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) + x₂ * (l ^ 2 - x₁ - x₂) := by
    rcases hl with ⟨hne, h⟩ | ⟨h, h', h2, hl⟩
    · apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
      rw [hline] at c₂
      linear_combination c₂ - c₁
    · subst h h'
      linear_combination (-1) * hl
  have hβ : x₁ * x₂ * (l ^ 2 - x₁ - x₂) = (y₁ - l * x₁) ^ 2 - B := by
    linear_combination x₁ * hα * (-1) - c₁
  have hc : (y₁ - l * x₁) * m = 1 := by
    linear_combination l₁ - x₁ * hlm
  have hn' : n = -(l * m) := by linear_combination hlm
  refine third_point hA hB hM hx₁ hx₂ hm0 l₁ l₂ ?_ ?_ ?_ ?_ hn hmm
  · linear_combination hc + (l ^ 2 - x₁ - x₂) * hlm
  · rw [hn']
    ring
  · rw [← hα, hn']
    linear_combination (-2 * l * m) * hc
  · rw [hβ]
    linear_combination ((y₁ - l * x₁) * m + 1) * hc
end GlobalTheory.UltrametricLineBounds
