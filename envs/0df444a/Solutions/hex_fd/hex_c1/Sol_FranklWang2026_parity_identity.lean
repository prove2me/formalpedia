-- Prove2me | solution 1 for FranklWang2026.parity_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:14:39.348831+00:00
-- url     : https://prove2.me/submissions/8b9ee105-8bee-494f-94e8-f07d86d2f1ef

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib
open FranklWang2026

open Finset

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (k : ℕ) (hk : 1 ≤ k)
    (h : IsRUnion k F) :
    ∑ S : Finset α, (-1 : ℝ) ^ S.card * fourier F S ^ k = 0 := by
  classical
  have hw : ∀ S A : Finset α, walsh S A = ∏ i ∈ S, (if i ∈ A then (-1 : ℝ) else 1) := by
    intro S A
    unfold walsh
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.prod_const]
  haveI : NeZero k := ⟨by omega⟩
  have key : ∀ f : Fin k → Finset α, (∀ j, f j ∈ F) →
      ∑ S : Finset α, (-1 : ℝ) ^ S.card * ∏ j, walsh S (f j) = 0 := by
    intro f hf
    obtain ⟨x, hx⟩ : ∃ x, ∀ j, x ∉ f j := by
      have hu := h (Finset.univ.image f)
        (by
          intro A hA
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hA
          exact hf j)
        (Finset.univ_nonempty.image f)
        (Finset.card_image_le.trans (by simp))
      by_contra hc
      push_neg at hc
      apply hu
      ext y
      simp only [Finset.mem_univ, iff_true, Finset.mem_sup, Finset.mem_image, id]
      obtain ⟨j, hj⟩ := hc y
      exact ⟨f j, ⟨j, trivial, rfl⟩, hj⟩
    have hS : ∀ S : Finset α, (-1 : ℝ) ^ S.card * ∏ j, walsh S (f j) =
        ∏ i ∈ S, (-1 * ∏ j, (if i ∈ f j then (-1 : ℝ) else 1)) := by
      intro S
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      simp_rw [hw]
      exact Finset.prod_comm
    rw [Finset.sum_congr rfl (fun S _ => hS S)]
    rw [show (Finset.univ : Finset (Finset α)) = (Finset.univ : Finset α).powerset from
      Finset.powerset_univ.symm, ← Finset.prod_one_add]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simp [hx]
  unfold FranklWang2026.fourier
  have hexp : ∀ S : Finset α, (∑ A ∈ F, walsh S A) ^ k =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => F), ∏ j, walsh S (f j) := by
    intro S
    rw [← Finset.prod_univ_sum, Fin.prod_const]
  simp_rw [div_pow, hexp]
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_zero (fun f hf => key f (fun j => Fintype.mem_piFinset.mp hf j)), zero_div]


