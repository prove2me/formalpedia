-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P12.example6_threeToTwo
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:45:04.437634+00:00
-- url     : https://prove2.me/submissions/0b92cc13-ed07-49cb-b392-834edc46406b

import Definitions.hex_09.hex_7e.Def_QAlgorithms_Papers_Independent_Extend50_P12
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open Matrix QAlgorithms.Papers.Independent.Extend50.P12

lemma sum_fin3 {α : Type*} [Fintype α] (f : (Fin 3 → α) → ℂ) :
    ∑ a, f a = ∑ i, ∑ j, ∑ k, f ![i, j, k] := by
  let e : α × α × α ≃ (Fin 3 → α) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun a => (a 0, a 1, a 2)
      left_inv := fun p => by simp
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

lemma jw32 {d : ℕ} (a : Fin 3 → Fin d) (y : Fin 2 → Fin d) :
    joinWords a y = ![a 0, a 1, a 2, y 0, y 1] := by
  funext i; fin_cases i <;> rfl

lemma perm5 {α : Type*} (f g : Fin 5 → α) : f = g ∘ (finRotate 5).symm ↔
    (f 0 = g 4 ∧ f 1 = g 0 ∧ f 2 = g 1 ∧ f 3 = g 2 ∧ f 4 = g 3) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩; funext i; fin_cases i <;> assumption

theorem solution (d : ℕ) (hd : 0 < d) (X1 X2 X3 : LocalMatrix d) :
    productInputContraction (r := 3) (m := 2)
      (transposeRegisterSet {1} (permutation d 5 (finRotate 5))) ![X1, X2, X3] =
    transposeRegisterSet {1}
      (reshuffleTwo (homogeneousTensorPair (X3 * X2.transpose * X1) 1)) := by
  funext y z
  simp only [productInputContraction, transposeRegisterSet, permutation,
    QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, reshuffleTwo, reshuffleSites,
    homogeneousTensorPair, tensorMatrices, perm5, jw32]
  rw [sum_fin3]
  simp_rw [sum_fin3]
  simp [Fin.prod_univ_succ, Matrix.mul_apply, Matrix.one_apply, Function.update_apply]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, if_true]
  by_cases h : y 1 = z 0
  · rw [if_pos h, if_pos h.symm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [if_neg h, if_neg (Ne.symm h)]
