-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_3_two_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:45:25.788754+00:00
-- url     : https://prove2.me/submissions/8956fbc2-8e04-42f8-b7c2-6ff5c71a07cd

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_3_two_product' {α β : Type} (I : Finset α) (J : Finset β) (a : α → ℝ) (b : β → ℝ)
    (X εh : ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) (hX : ∏ i ∈ I, a i ≤ X)
    (hb0 : ∀ j ∈ J, 0 ≤ b j) (hb1 : ∀ j ∈ J, b j ≤ 1) (j0 : β) (hj0 : j0 ∈ J) (hεh : b j0 ≤ εh) :
    (∏ i ∈ I, a i) * (∏ j ∈ J, b j) ≤ εh * X := by
  classical
  have hA : 0 ≤ ∏ i ∈ I, a i := Finset.prod_nonneg ha
  have hsplit : ∏ j ∈ J, b j = b j0 * ∏ j ∈ J.erase j0, b j := (Finset.mul_prod_erase J b hj0).symm
  have hrest0 : 0 ≤ ∏ j ∈ J.erase j0, b j :=
    Finset.prod_nonneg fun j hj => hb0 j (Finset.mem_of_mem_erase hj)
  have hrest1 : ∏ j ∈ J.erase j0, b j ≤ 1 :=
    Finset.prod_le_one (fun j hj => hb0 j (Finset.mem_of_mem_erase hj))
      (fun j hj => hb1 j (Finset.mem_of_mem_erase hj))
  have hB : ∏ j ∈ J, b j ≤ εh := by
    rw [hsplit]
    have h0 := hb0 j0 hj0
    calc b j0 * ∏ j ∈ J.erase j0, b j ≤ b j0 * 1 := mul_le_mul_of_nonneg_left hrest1 h0
      _ ≤ εh := by linarith
  have hB0 : 0 ≤ ∏ j ∈ J, b j := Finset.prod_nonneg hb0
  have hεh0 : 0 ≤ εh := le_trans hB0 hB
  calc (∏ i ∈ I, a i) * (∏ j ∈ J, b j) ≤ (∏ i ∈ I, a i) * εh := mul_le_mul_of_nonneg_left hB hA
    _ ≤ X * εh := mul_le_mul_of_nonneg_right hX hεh0
    _ = εh * X := mul_comm _ _

end ProperEqExtensive.Sec4

theorem solution {α β : Type} (I : Finset α) (J : Finset β) (a : α → ℝ) (b : β → ℝ)
    (X εh : ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) (hX : ∏ i ∈ I, a i ≤ X)
    (hb0 : ∀ j ∈ J, 0 ≤ b j) (hb1 : ∀ j ∈ J, b j ≤ 1) (j0 : β) (hj0 : j0 ∈ J) (hεh : b j0 ≤ εh) :
    (∏ i ∈ I, a i) * (∏ j ∈ J, b j) ≤ εh * X :=
  ProperEqExtensive.Sec4.lemma_4_3_two_product' I J a b X εh ha hX hb0 hb1 j0 hj0 hεh
