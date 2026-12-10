-- Prove2me | solution 1 for Mata2024.Bridges.terminalCashRepack
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:31:33.726915+00:00
-- url     : https://prove2.me/submissions/e568382b-3aa2-4421-8269-cdd7adfa3170

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (L R Wp Wn : ℝ≥0∞) (β r : ℝ) (hβ : 0 ≤ β) (hr : 0 < r)
    (hR : R < ⊤) (hN : Wn < ⊤) :
    (L : EReal) - (β : EReal)*(R : EReal) + (r : EReal)*((Wp : EReal)-(Wn : EReal)) =
      ((L+ENNReal.ofReal r*Wp : ℝ≥0∞) : EReal) -
        ((ENNReal.ofReal β*R+ENNReal.ofReal r*Wn : ℝ≥0∞) : EReal) := by
  lift R to NNReal using hR.ne
  lift Wn to NNReal using hN.ne
  lift β to NNReal using hβ
  obtain ⟨r, rfl⟩ : ∃ r' : NNReal, (r' : ℝ) = r := ⟨⟨r, hr.le⟩, rfl⟩
  have hr' : (0 : NNReal) < r := by exact_mod_cast hr
  simp only [ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_add, EReal.coe_ennreal_mul]
  have h1 : ∀ x : NNReal, ((x : ℝ≥0∞) : EReal) = ((x : ℝ) : EReal) := fun x => rfl
  simp only [h1]
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr'
  have hm : ∀ x : ℝ, ((r : ℝ) : EReal) * (x : EReal) = ((r * x : ℝ) : EReal) := fun x => (EReal.coe_mul _ _).symm
  rw [← EReal.coe_mul, ← EReal.coe_mul]
  rcases eq_or_ne L ⊤ with rfl | hL <;> rcases eq_or_ne Wp ⊤ with rfl | hW
  · simp only [EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hrp, EReal.top_sub_coe, EReal.top_add_top]
    first
      | (rw [← EReal.coe_add, EReal.top_sub_coe])
      | (rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, EReal.top_sub_coe, EReal.top_add_coe, ← EReal.coe_add, EReal.top_sub_coe, EReal.top_add_coe])
      | (rw [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_add_top, EReal.coe_add_top, EReal.top_sub_coe]; simp [EReal.sub_eq_add_neg, EReal.coe_neg, EReal.coe_add_top])
  · lift Wp to NNReal using hW
    simp only [EReal.coe_ennreal_top, h1]
    simp only [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add, EReal.top_add_coe, EReal.top_sub_coe]
  · lift L to NNReal using hL
    simp only [EReal.coe_ennreal_top, h1, EReal.coe_mul_top_of_pos hrp]
    simp only [← EReal.coe_add, EReal.coe_add_top, EReal.top_sub_coe]
    rw [← EReal.coe_sub, EReal.coe_mul_top_of_pos hrp, EReal.coe_add_top]
  · lift L to NNReal using hL
    lift Wp to NNReal using hW
    simp only [h1, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
    congr 1
    ring
