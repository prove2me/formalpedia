-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P12.tableI_all_evaluations
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:07:55.433672+00:00
-- url     : https://prove2.me/submissions/fe373204-5284-4dc8-b955-ad7585155e60

import Definitions.hex_09.hex_7e.Def_QAlgorithms_Papers_Independent_Extend50_P12
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open Matrix QAlgorithms.Papers.Independent.Extend50.P12

lemma sum_fin1 {α : Type*} [Fintype α] (f : (Fin 1 → α) → ℂ) :
    ∑ a, f a = ∑ i, f ![i] := by
  let e : α ≃ (Fin 1 → α) :=
    { toFun := fun p => ![p]
      invFun := fun a => a 0
      left_inv := fun p => by simp
      right_inv := fun a => by funext i; fin_cases i; rfl }
  rw [← e.sum_comp]
  rfl

lemma sum_fin2 {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℂ) :
    ∑ a, f a = ∑ i, ∑ j, f ![i, j] := by
  let e : α × α ≃ (Fin 2 → α) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun a => (a 0, a 1)
      left_inv := fun p => by simp
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

lemma jw12 {d : ℕ} (a : Fin 1 → Fin d) (y : Fin 2 → Fin d) :
    joinWords a y = ![a 0, y 0, y 1] := by
  funext i; fin_cases i <;> rfl

lemma jw21 {d : ℕ} (a : Fin 2 → Fin d) (y : Fin 1 → Fin d) :
    joinWords a y = ![a 0, a 1, y 0] := by
  funext i; fin_cases i <;> rfl

lemma perm3 {α : Type*} (π : Equiv.Perm (Fin 3)) (f g : Fin 3 → α) : f = g ∘ π.symm ↔
    (f 0 = g (π.symm 0) ∧ f 1 = g (π.symm 1) ∧ f 2 = g (π.symm 2)) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption

@[simp] lemma ps1 (k : Fin 3) : (1 : Equiv.Perm (Fin 3)).symm k = k := rfl
@[simp] lemma ps2a : (Equiv.swap (0:Fin 3) 1 * Equiv.swap 1 2).symm 0 = 2 := by decide
@[simp] lemma ps2b : (Equiv.swap (0:Fin 3) 1 * Equiv.swap 1 2).symm 1 = 0 := by decide
@[simp] lemma ps2c : (Equiv.swap (0:Fin 3) 1 * Equiv.swap 1 2).symm 2 = 1 := by decide
@[simp] lemma ps3a : (Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1).symm 0 = 1 := by decide
@[simp] lemma ps3b : (Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1).symm 1 = 2 := by decide
@[simp] lemma ps3c : (Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1).symm 2 = 0 := by decide

lemma one_perm (d : ℕ) : (1 : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) = permutation d 3 1 := by
  ext y x; rfl

lemma expand (d : ℕ) (a : Fin 6 → ℂ) : permutationExpansion d a =
    a 0 • permutation d 3 1 + a 1 • permutation d 3 (Equiv.swap 0 1) +
    a 2 • permutation d 3 (Equiv.swap 1 2) + a 3 • permutation d 3 (Equiv.swap 0 2) +
    a 4 • permutation d 3 (Equiv.swap 0 1 * Equiv.swap 1 2) +
    a 5 • permutation d 3 (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  simp [permutationExpansion, Fin.sum_univ_six, wernerPermutations, one_perm]


lemma tabF (d : ℕ) (a : Fin 6 → ℂ) (A : LocalMatrix d) (s : Fin 6) :
    tripartiteF (permutationExpansion d a) (tableSubsets s) A = tableF a A s := by
  funext y z
  rw [expand]
  fin_cases s <;>
  simp only [tripartiteF, tableSubsets, tableF, productInputContraction, transposeRegisterSet,
    permutation, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, jw12, perm3,
    Matrix.add_apply, Matrix.smul_apply, sum_fin1] <;>
  simp [Equiv.swap_apply_def, homogeneousTensorPair, transposeRegisterSet,
    tensorMatrices, reshuffleTwo, reshuffleSites, Function.update_apply, Matrix.one_apply, Matrix.trace,
    Fin.prod_univ_succ, Finset.mul_sum, add_mul, Finset.sum_add_distrib] <;>
  simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.mem_univ,
    if_true, Finset.sum_const_zero] <;>
  (by_cases h1 : y 0 = z 0 <;> by_cases h2 : y 1 = z 1 <;> by_cases h3 : y 0 = z 1 <;>
   by_cases h4 : y 1 = z 0 <;> by_cases h5 : y 0 = y 1 <;> by_cases h6 : z 0 = z 1 <;>
   simp only [@eq_comm _ (z 0) (y 0), @eq_comm _ (z 1) (y 1), @eq_comm _ (z 1) (y 0),
    @eq_comm _ (z 0) (y 1), @eq_comm _ (y 1) (y 0), @eq_comm _ (z 1) (z 0),
    h1, h2, h3, h4, h5, h6, if_true, if_false])


lemma sum_ite_out {ι : Type*} [Fintype ι] (p : Prop) [Decidable p] (f : ι → ℂ) :
    (∑ x, if p then f x else 0) = if p then ∑ x, f x else 0 := by
  split_ifs <;> simp

set_option maxHeartbeats 8000000 in
lemma tabG (d : ℕ) (a : Fin 6 → ℂ) (A B : LocalMatrix d) (s : Fin 6) :
    tripartiteG (permutationExpansion d a) (tableSubsets s) A B = tableG a A B s := by
  funext i j
  rw [expand]
  fin_cases s <;>
  simp only [tripartiteG, tableSubsets, tableG, productInputContraction, transposeRegisterSet,
    permutation, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, jw21, perm3,
    Matrix.add_apply, Matrix.smul_apply, sum_fin2] <;>
  simp [Equiv.swap_apply_def, Matrix.one_apply, Matrix.trace, Matrix.mul_apply,
    Fin.prod_univ_succ, Finset.mul_sum, add_mul, Finset.sum_add_distrib] <;>
  simp only [ite_and, sum_ite_out, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] <;>
  (congr 1; congr 1; congr 1; congr 1; congr 1) <;>
  (try split_ifs) <;>
  (first
    | rfl
    | (exfalso; rename_i h1 h2; first | exact h2 h1.symm | exact h1 h2.symm)
    | ((try simp only [Finset.sum_mul, Finset.mul_sum]); refine Finset.sum_congr rfl fun _ _ => ?_; ring1)
    | ((try simp only [Finset.sum_mul, Finset.mul_sum]);
       refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring1)
    | ((try simp only [Finset.sum_mul, Finset.mul_sum]); rw [Finset.sum_comm]; done)
    | ((try simp only [Finset.sum_mul, Finset.mul_sum]); rw [Finset.sum_comm];
       refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring1)
    | skip)

theorem solution (d : ℕ) (hd : 0 < d) (a : Fin 6 → ℂ)
    (hpositive : (permutationExpansion d a).PosSemidef)
    (htrace : Matrix.trace (permutationExpansion d a) = 1) :
    let rho := permutationExpansion d a
    (∀ s : Fin 6, ∀ A : LocalMatrix d,
      tripartiteF rho (tableSubsets s) A = tableF a A s) ∧
    (∀ s : Fin 6, ∀ A B : LocalMatrix d,
      tripartiteG rho (tableSubsets s) A B = tableG a A B s) ∧
    (∀ A : LocalMatrix d,
      tripartiteF rho {2} A.transpose = tripartiteF rho {0, 2} A ∧
      tripartiteF rho {1} A.transpose = tripartiteF rho {0, 1} A) ∧
    (∀ A B : LocalMatrix d,
      tripartiteG rho {0, 2} A.transpose B.transpose = tripartiteG rho {1, 2} A B ∧
      tripartiteG rho {0} A.transpose B.transpose = tripartiteG rho {1} A B) := by
  intro rho
  refine ⟨fun s A => tabF d a A s, fun s A B => tabG d a A B s, fun A => ?_, fun A B => ?_⟩
  · have e2 := tabF d a A.transpose 2
    have e4 := tabF d a A 4
    have e1 := tabF d a A.transpose 1
    have e3 := tabF d a A 3
    simp only [tableSubsets] at e1 e2 e3 e4
    simp only [Matrix.cons_val] at e1 e2 e3 e4
    refine ⟨?_, ?_⟩
    · rw [e2, e4]; simp [tableF, Matrix.trace_transpose]
    · rw [e1, e3]; simp [tableF, Matrix.trace_transpose]
  · have e4 := tabG d a A.transpose B.transpose 4
    have e5 := tabG d a A B 5
    have e0 := tabG d a A.transpose B.transpose 0
    have e1 := tabG d a A B 1
    simp only [tableSubsets] at e0 e1 e4 e5
    simp only [Matrix.cons_val] at e0 e1 e4 e5
    have ht : Matrix.trace (A * B.transpose) = Matrix.trace (A.transpose * B) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    refine ⟨?_, ?_⟩
    · rw [e4, e5]; simp [tableG, Matrix.trace_transpose, ht]
    · rw [e0, e1]; simp [tableG, Matrix.trace_transpose]
