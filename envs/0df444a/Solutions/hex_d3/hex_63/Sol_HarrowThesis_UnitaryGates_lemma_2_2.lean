-- Prove2me | solution 1 for HarrowThesis.UnitaryGates.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T13:41:34.455256+00:00
-- url     : https://prove2.me/submissions/fb964b3c-6109-4b67-bb5b-e9009511c670

import Mathlib
import Definitions.hex_f6.hex_be.Def_HarrowThesis_UnitaryGates_Schmidt

set_option autoImplicit false
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open HarrowThesis.UnitaryGates in
theorem h22_op_ne {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix (A × B) (A × B) ℂ) :
    {m : ℕ | ∃ (MA : Fin m → Matrix A A ℂ) (MB : Fin m → Matrix B B ℂ),
      M = ∑ i, (MA i ⊗ₖ MB i)}.Nonempty := by
  let e := Fintype.equivFin (A × A)
  refine ⟨Fintype.card (A × A), fun i => Matrix.single (e.symm i).1 (e.symm i).2 1,
    fun i => Matrix.of fun b b' => M ((e.symm i).1, b) ((e.symm i).2, b'), ?_⟩
  rw [e.symm.sum_comp (fun p : A × A => Matrix.single p.1 p.2 (1 : ℂ) ⊗ₖ
    Matrix.of fun b b' => M (p.1, b) (p.2, b'))]
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (a, a')]
  · simp
  · rintro ⟨c, c'⟩ - hne
    have : ¬ (c = a ∧ c' = a') := fun h => hne (by rw [h.1, h.2])
    simp [this]
  · simp

open HarrowThesis.UnitaryGates in
theorem h22_vec_ne {A B : Type} [Fintype A] [DecidableEq A] (ψ : A × B → ℂ) :
    {l : ℕ | ∃ (α : Fin l → A → ℂ) (β : Fin l → B → ℂ), ψ = ∑ i, tensorVec (α i) (β i)}.Nonempty := by
  let e := Fintype.equivFin A
  refine ⟨Fintype.card A, fun i => Pi.single (e.symm i) 1, fun i b => ψ (e.symm i, b), ?_⟩
  rw [e.symm.sum_comp (fun p : A => tensorVec (Pi.single p (1 : ℂ)) fun b => ψ (p, b))]
  ext ⟨a, b⟩
  simp [tensorVec, Finset.sum_apply, Pi.single_apply]

open HarrowThesis.UnitaryGates in
theorem h22_op_le {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U V : Matrix (A × B) (A × B) ℂ) {m n : ℕ}
    (UA : Fin m → Matrix A A ℂ) (UB : Fin m → Matrix B B ℂ) (hU : U = ∑ i, (UA i ⊗ₖ UB i))
    (VA : Fin n → Matrix A A ℂ) (VB : Fin n → Matrix B B ℂ) (hV : V = ∑ i, (VA i ⊗ₖ VB i)) :
    opSchmidtRank (U * V) ≤ m * n := by
  refine Nat.sInf_le ⟨fun i => UA (finProdFinEquiv.symm i).1 * VA (finProdFinEquiv.symm i).2,
    fun i => UB (finProdFinEquiv.symm i).1 * VB (finProdFinEquiv.symm i).2, ?_⟩
  rw [hU, hV, finProdFinEquiv.symm.sum_comp (fun p => (UA p.1 * VA p.2) ⊗ₖ (UB p.1 * VB p.2)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [Matrix.mul_kronecker_mul]

open HarrowThesis.UnitaryGates in
theorem h22_vec_le {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) (ψ : A × B → ℂ) {m n : ℕ}
    (UA : Fin m → Matrix A A ℂ) (UB : Fin m → Matrix B B ℂ) (hU : U = ∑ i, (UA i ⊗ₖ UB i))
    (α : Fin n → A → ℂ) (β : Fin n → B → ℂ) (hψ : ψ = ∑ i, tensorVec (α i) (β i)) :
    schmidtNumber (U *ᵥ ψ) ≤ m * n := by
  refine Nat.sInf_le ⟨fun i => UA (finProdFinEquiv.symm i).1 *ᵥ α (finProdFinEquiv.symm i).2,
    fun i => UB (finProdFinEquiv.symm i).1 *ᵥ β (finProdFinEquiv.symm i).2, ?_⟩
  rw [hU, hψ, finProdFinEquiv.symm.sum_comp
    (fun p => tensorVec (UA p.1 *ᵥ α p.2) (UB p.1 *ᵥ β p.2)),
    Fintype.sum_prod_type, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

open HarrowThesis.UnitaryGates in
theorem solution {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U V : Matrix (A × B) (A × B) ℂ) (ψ : A × B → ℂ) :
    opSchmidtRank (U * V) ≤ opSchmidtRank U * opSchmidtRank V ∧
    schmidtNumber (U *ᵥ ψ) ≤ opSchmidtRank U * schmidtNumber ψ := by
  obtain ⟨UA, UB, hU⟩ := Nat.sInf_mem (h22_op_ne U)
  obtain ⟨VA, VB, hV⟩ := Nat.sInf_mem (h22_op_ne V)
  obtain ⟨α, β, hψ⟩ := Nat.sInf_mem (h22_vec_ne ψ)
  exact ⟨h22_op_le U V UA UB hU VA VB hV, h22_vec_le U ψ UA UB hU α β hψ⟩
