-- Prove2me | solution 1 for AutobidInapprox.approx_scale_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:39:21.397554+00:00
-- url     : https://prove2.me/submissions/077734fd-0397-4b37-9a31-d27bfb7ddc05

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem fold_max_mul_aux' {α : Type} (s : Finset α) (f : α → ℝ) (η : ℝ) (hη : 0 ≤ η) :
    s.fold max 0 (fun a => η * f a) = η * s.fold max 0 f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, ih, mul_max_of_nonneg _ _ hη]

end AutobidInapprox

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (η : ℝ) (hη : 0 < η) (β : ℝ) (m : N → ℝ) (x : N → S → ℝ) :
    I.IsApproxEquilibrium β m x ↔ (I.scale η).IsApproxEquilibrium β m x := by
  have hbid : ∀ i j, (I.scale η).bid m i j = η * I.bid m i j := by
    intro i j; simp [Instance.bid, Instance.scale]; ring
  have hho : ∀ i j, (I.scale η).highestOther m i j = η * I.highestOther m i j := by
    intro i j
    unfold Instance.highestOther
    simp_rw [hbid]
    exact fold_max_mul_aux' _ _ η hη.le
  have hval : ∀ i j, (I.scale η).val i j = η * I.val i j := fun i j => rfl
  have hM : (I.scale η).M = I.M := rfl
  have sV : ∀ i, ∑ j, x i j * (I.scale η).val i j = η * ∑ j, x i j * I.val i j := by
    intro i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hval]; ring
  have sP : ∀ i, ∑ j, x i j * (I.scale η).highestOther m i j
      = η * ∑ j, x i j * I.highestOther m i j := by
    intro i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hho]; ring
  unfold Instance.IsApproxEquilibrium
  simp only [hM, sV, sP, hbid]
  have k1 : ∀ a b : ℝ, (1 - β) * (η * a) ≤ η * b ↔ (1 - β) * a ≤ b := by
    intro a b
    rw [show (1 - β) * (η * a) = η * ((1 - β) * a) by ring]
    exact mul_le_mul_iff_right₀ hη
  have k2 : ∀ a b : ℝ, η * a ≤ (1 + β) * (η * b) ↔ a ≤ (1 + β) * b := by
    intro a b
    rw [show (1 + β) * (η * b) = η * ((1 + β) * b) by ring]
    exact mul_le_mul_iff_right₀ hη
  simp only [k1, k2]
