-- Prove2me | solution 1 for FoundationsML.ModelSelection.rademacher_complexity_nonneg_binary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:14.653998+00:00
-- url     : https://prove2.me/submissions/5a44732b-c8c8-4ecb-85b7-0d91cd28fa39

import Mathlib
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection.RCAux
open FoundationsML.ModelSelection

lemma sum_sign_eq_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have hinv : Function.Involutive (fun σ : Fin m → Bool => fun j => !σ j) := by
    intro σ; funext j; simp
  have h := Fintype.sum_equiv (hinv.toPerm _) (fun σ : Fin m → Bool => (if σ i then (1 : ℝ) else -1))
    (fun σ => -(if σ i then (1 : ℝ) else -1)) (by
      intro σ; simp only [Function.Involutive.coe_toPerm]
      rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h])
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma sum_lin_eq_zero {X : Type*} {m : ℕ} (S : Fin m → X) (g : X → ℝ) :
    ∑ σ : Fin m → Bool, (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sign_eq_zero, zero_mul, Finset.sum_const_zero, mul_zero]

lemma erc_nonneg {X : Type*} {m : ℕ} (H : Set (X → ℝ)) (hne : H.Nonempty)
    (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) (S : Fin m → X) :
    0 ≤ EmpiricalRademacherComplexity H S := by
  unfold EmpiricalRademacherComplexity
  obtain ⟨h0, hh0⟩ := hne
  apply mul_nonneg (by positivity)
  rw [← sum_lin_eq_zero S h0]
  apply Finset.sum_le_sum; intro σ _
  refine le_csSup ?_ (Set.mem_image_of_mem _ hh0)
  refine ⟨∑ i : Fin m, (1 / (m : ℝ)), ?_⟩
  rintro y ⟨p, hp, rfl⟩
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have : 0 ≤ 1 / (m : ℝ) := by positivity
  rcases hH p hp (S i) with h | h <;> split_ifs <;> rw [h] <;> nlinarith

end FoundationsML.ModelSelection.RCAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.RCAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) (m : ℕ) (H : Set (X → ℝ))
    (hne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) :
    0 ≤ RademacherComplexity D H m :=
  integral_nonneg (fun S => erc_nonneg H hne hH S)
