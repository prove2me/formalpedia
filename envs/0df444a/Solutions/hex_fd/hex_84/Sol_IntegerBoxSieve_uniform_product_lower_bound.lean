-- Prove2me | solution 1 for IntegerBoxSieve.uniform_product_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:20:07.177466+00:00
-- url     : https://prove2.me/submissions/1b0351f9-4958-4f86-a8bf-daf8e5c24b2a

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_c5.hex_55.Thm_IntegerBoxSieve_sum_inv_sq_le_of_lt

set_option autoImplicit false


section



namespace IntegerBoxSieve



private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (S : Finset ι)
    (x : ι → ℚ) (h₀ : ∀ p ∈ S, 0 ≤ x p) (h₁ : ∀ p ∈ S, x p ≤ 1) :
    1 - (∑ p ∈ S, x p) ≤ ∏ p ∈ S, (1-x p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      rw [Finset.sum_insert hp,Finset.prod_insert hp]
      have hs : 0 ≤ ∑ j ∈ S, x j :=
        Finset.sum_nonneg (fun j hj => h₀ j (Finset.mem_insert_of_mem hj))
      have he := ih (fun j hj => h₀ j (Finset.mem_insert_of_mem hj))
        (fun j hj => h₁ j (Finset.mem_insert_of_mem hj))
      calc
        _ ≤ (1-x p)*(1-(∑ j ∈ S, x j)) := by
          nlinarith [mul_nonneg (h₀ p (Finset.mem_insert_self _ _)) hs]
        _ ≤ _ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (h₁ p (Finset.mem_insert_self _ _)))

/-- Positive local proportions with losses bounded by a reciprocal square
have a uniform positive lower bound for every finite product. -/
theorem _root_.solution (w : ℕ → ℚ) (hw : ∀ p, 0 < w p ∧ w p ≤ 1)
    (C : ℚ) (hC : 0 ≤ C) (hloss : ∀ p > 0, 1-w p ≤ C/(p : ℚ)^2) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ S : Finset ℕ, δ ≤ ∏ p ∈ S, w p := by
  classical
  obtain ⟨B,hB⟩ := exists_nat_gt (2*C + 1)
  have hB' : (0 : ℚ) < (B : ℚ) := by linarith
  have hB0 : 0 < B := by exact_mod_cast hB'
  let head := Finset.range (B+1)
  let δ := (∏ p ∈ head, w p)/2
  have hhead : 0 < ∏ p ∈ head, w p := Finset.prod_pos (fun p _ => (hw p).1)
  refine ⟨δ,div_pos hhead (by positivity),fun S => ?_⟩
  let A := S.filter (fun p => p ≤ B)
  let T := S.filter (fun p => ¬p ≤ B)
  have hA : A ⊆ head := fun _ hp => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
  have hT (p : ℕ) (hp : p ∈ T) : B < p := lt_of_not_ge (Finset.mem_filter.mp hp).2
  have hheadle : (∏ p ∈ head, w p) ≤ ∏ p ∈ A, w p :=
    Finset.prod_le_prod_of_subset_of_le_one hA (fun p _ => (hw p).1.le) (fun p _ _ => (hw p).2)
  have hs : ∑ p ∈ T, (1-w p) ≤ 1/2 := by
    calc
      _ ≤ ∑ p ∈ T, C*((1 : ℚ)/(p : ℚ)^2) := Finset.sum_le_sum (fun p hp => by
        rw [mul_one_div]; exact hloss p (lt_trans hB0 (hT p hp)))
      _ ≤ C*(1/(B : ℚ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_of_lt B hB0 T hT) hC
      _ ≤ _ := by rw [mul_one_div,div_le_iff₀ hB']; linarith
  have hTle : (1/2 : ℚ) ≤ ∏ p ∈ T, w p := by
    have ht := one_sub_sum_le_prod_one_sub T (fun p => 1-w p)
      (fun p _ => sub_nonneg.mpr (hw p).2) (fun p _ => by linarith [(hw p).1])
    simp only [sub_sub_cancel] at ht
    exact (by linarith : (1/2 : ℚ) ≤ 1 - ∑ p ∈ T, (1-w p)).trans ht
  calc
    δ = (∏ p ∈ head, w p)*(1/2) := by dsimp [δ]; ring
    _ ≤ (∏ p ∈ A, w p)*(∏ p ∈ T, w p) :=
      mul_le_mul hheadle hTle (by positivity) (hhead.le.trans hheadle)
    _ = _ := Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ B) w

end IntegerBoxSieve

end
