-- Prove2me | solution 1 for ChoresWMMS.lemma_4_tables
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:03:36.147898+00:00
-- url     : https://prove2.me/submissions/ab2b3c0b-d195-4cbe-a286-733204090de2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChoresWMMS.L4T

lemma fin2c (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

end ChoresWMMS.L4T

open ChoresWMMS.L4T in
theorem solution {M : Type} [Fintype M] (v₁ v₂ : M → ℝ) (hv₁ : ∀ e, 0 ≤ v₁ e) (hv₂ : ∀ e, 0 ≤ v₂ e)
    (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (B C : M → Fin 2)
    (hB0 : (∑ e, if B e = 0 then v₁ e else 0) = w₁) (hB1 : (∑ e, if B e = 1 then v₁ e else 0) = w₂)
    (hC0 : (∑ e, if C e = 0 then v₂ e else 0) = w₁) (hC1 : (∑ e, if C e = 1 then v₂ e else 0) = w₂) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
      (∑ e, if (B e = 0 ∧ C e = 0) then v₁ e else 0) = a * w₁ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) then v₁ e else 0) = (1 - a) * w₁ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) then v₁ e else 0) = d * w₂ ∧
      (∑ e, if (B e = 1 ∧ C e = 1) then v₁ e else 0) = (1 - d) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) then v₂ e else 0) = b * w₁ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) then v₂ e else 0) = (1 - c) * w₂ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) then v₂ e else 0) = (1 - b) * w₁ ∧
      (∑ e, if (B e = 1 ∧ C e = 1) then v₂ e else 0) = c * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 0 ∧ C e = 1) then v₁ e else 0) = w₁ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₂ e else 0) = (1 - b) * w₁ + c * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 0) then v₁ e else 0) = a * w₁ + d * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 1) then v₂ e else 0) = w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = a * w₁ + (1 - d) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 0) then v₂ e else 0) = (1 - b) * w₁ + (1 - c) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 0) then v₁ e else 0) = (1 - a) * w₁ + d * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₂ e else 0) = b * w₁ + c * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = (1 - a) * w₁ + (1 - d) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 0) then v₂ e else 0) = w₁ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 0 ∧ C e = 1) then v₂ e else 0) = b * w₁ + (1 - c) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = w₁ + (1 - d) * w₂ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) then v₂ e else 0) = (1 - b) * w₁ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = (1 - a) * w₁ + w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) then v₂ e else 0) = b * w₁ := by
  classical
  set p00 := (∑ e, if B e = 0 ∧ C e = 0 then v₁ e else 0) with hp00
  set p01 := (∑ e, if B e = 0 ∧ C e = 1 then v₁ e else 0) with hp01
  set p10 := (∑ e, if B e = 1 ∧ C e = 0 then v₁ e else 0) with hp10
  set p11 := (∑ e, if B e = 1 ∧ C e = 1 then v₁ e else 0) with hp11
  set q00 := (∑ e, if B e = 0 ∧ C e = 0 then v₂ e else 0) with hq00
  set q01 := (∑ e, if B e = 0 ∧ C e = 1 then v₂ e else 0) with hq01
  set q10 := (∑ e, if B e = 1 ∧ C e = 0 then v₂ e else 0) with hq10
  set q11 := (∑ e, if B e = 1 ∧ C e = 1 then v₂ e else 0) with hq11
  have np00 : 0 ≤ p00 := Finset.sum_nonneg (fun e _ => by split_ifs <;> first | exact hv₁ e | exact le_refl 0)
  have np01 : 0 ≤ p01 := Finset.sum_nonneg (fun e _ => by split_ifs <;> first | exact hv₁ e | exact le_refl 0)
  have np10 : 0 ≤ p10 := Finset.sum_nonneg (fun e _ => by split_ifs <;> first | exact hv₁ e | exact le_refl 0)
  have np11 : 0 ≤ p11 := Finset.sum_nonneg (fun e _ => by split_ifs <;> first | exact hv₁ e | exact le_refl 0)
  have nq00 : 0 ≤ q00 := Finset.sum_nonneg (fun e _ => by split_ifs <;> first | exact hv₂ e | exact le_refl 0)
  have nq01 : 0 ≤ q01 := Finset.sum_nonneg (fun e _ => by split_ifs <;> first | exact hv₂ e | exact le_refl 0)
  have nq10 : 0 ≤ q10 := Finset.sum_nonneg (fun e _ => by split_ifs <;> first | exact hv₂ e | exact le_refl 0)
  have nq11 : 0 ≤ q11 := Finset.sum_nonneg (fun e _ => by split_ifs <;> first | exact hv₂ e | exact le_refl 0)
  have sB0 : (∑ e, if B e = 0 then v₁ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₁ e else 0) + (∑ e, if B e = 0 ∧ C e = 1 then v₁ e else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc]
  have sB1 : (∑ e, if B e = 1 then v₁ e else 0) = (∑ e, if B e = 1 ∧ C e = 0 then v₁ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₁ e else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc]
  have sC0 : (∑ e, if C e = 0 then v₂ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₂ e else 0) + (∑ e, if B e = 1 ∧ C e = 0 then v₂ e else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc]
  have sC1 : (∑ e, if C e = 1 then v₂ e else 0) = (∑ e, if B e = 0 ∧ C e = 1 then v₂ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₂ e else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc]
  rw [sB0] at hB0; rw [sB1] at hB1; rw [sC0] at hC0; rw [sC1] at hC1
  refine ⟨p00 / w₁, q00 / w₁, q11 / w₂, p10 / w₂, by positivity, ?_, by positivity, ?_, by positivity, ?_, by positivity, ?_, ?_⟩
  · rw [div_le_one hw₁]; linarith
  · rw [div_le_one hw₁]; linarith
  · rw [div_le_one hw₂]; linarith
  · rw [div_le_one hw₂]; linarith
  have ew₁ : w₁ ≠ 0 := hw₁.ne'
  have ew₂ : w₂ ≠ 0 := hw₂.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 0 ∧ C e = 1) then v₁ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₁ e else 0) + (∑ e, if B e = 0 ∧ C e = 1 then v₁ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 1 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₂ e else 0) = (∑ e, if B e = 1 ∧ C e = 0 then v₂ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₂ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 0) then v₁ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₁ e else 0) + (∑ e, if B e = 1 ∧ C e = 0 then v₁ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 1) then v₂ e else 0) = (∑ e, if B e = 0 ∧ C e = 1 then v₂ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₂ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₁ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₁ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 0) then v₂ e else 0) = (∑ e, if B e = 0 ∧ C e = 1 then v₂ e else 0) + (∑ e, if B e = 1 ∧ C e = 0 then v₂ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 0) then v₁ e else 0) = (∑ e, if B e = 0 ∧ C e = 1 then v₁ e else 0) + (∑ e, if B e = 1 ∧ C e = 0 then v₁ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₂ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₂ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₂ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = (∑ e, if B e = 0 ∧ C e = 1 then v₁ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₁ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 0) then v₂ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₂ e else 0) + (∑ e, if B e = 1 ∧ C e = 0 then v₂ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 1 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = (∑ e, if B e = 1 ∧ C e = 0 then v₁ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₁ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 0 ∧ C e = 1) then v₂ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₂ e else 0) + (∑ e, if B e = 0 ∧ C e = 1 then v₂ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₁ e else 0) + (∑ e, if B e = 0 ∧ C e = 1 then v₁ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₁ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 1 ∧ C e = 0) then v₂ e else 0) = (∑ e, if B e = 1 ∧ C e = 0 then v₂ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = (∑ e, if B e = 0 ∧ C e = 1 then v₁ e else 0) + (∑ e, if B e = 1 ∧ C e = 0 then v₁ e else 0) + (∑ e, if B e = 1 ∧ C e = 1 then v₁ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
  · have hs : (∑ e, if (B e = 0 ∧ C e = 0) then v₂ e else 0) = (∑ e, if B e = 0 ∧ C e = 0 then v₂ e else 0) := by
      first
        | rfl
        | (simp only [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro e _
           rcases fin2c (B e) with hb | hb <;> rcases fin2c (C e) with hc | hc <;> simp [hb, hc])
    first | (rw [hs]; first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])) | first | (field_simp; done) | (field_simp; linarith) | linarith | (field_simp; ring_nf; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₁]; linarith) | (rw [sub_mul, div_mul_cancel₀ _ ew₂]; linarith) | (rw [div_mul_cancel₀ _ ew₁]) | (rw [div_mul_cancel₀ _ ew₂])
