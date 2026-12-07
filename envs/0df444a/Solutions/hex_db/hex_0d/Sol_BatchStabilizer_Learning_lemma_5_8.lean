-- Prove2me | solution 1 for BatchStabilizer.Learning.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:18:52.78784+00:00
-- url     : https://prove2.me/submissions/c04c8f9f-a45a-49ba-986b-657447f3b80b

import Mathlib
import Definitions.hex_9e.hex_4b.Def_BatchStabilizer_Learning_Target

open scoped ComplexOrder BigOperators Matrix Kronecker
open LindbladTolerant.Testing
open BatchStabilizer.Learning

theorem partialSyndrome_add {n : ℕ} (C : Label n ≃ₗ[ZMod 2] Label n)
    (L : Submodule (ZMod 2) (Label n)) (x y : Fin n → ZMod 2) :
    partialSyndrome C L (x + y) = partialSyndrome C L x + partialSyndrome C L y := by
  funext w
  simp [partialSyndrome, dotProduct_add]

theorem partialSyndrome_eq_iff {n : ℕ} (C : Label n ≃ₗ[ZMod 2] Label n)
    (L : Submodule (ZMod 2) (Label n)) (x y : Fin n → ZMod 2) :
    partialSyndrome C L x = partialSyndrome C L y ↔ partialSyndrome C L (x + y) = 0 := by
  rw [partialSyndrome_add]
  constructor
  · intro h; rw [h]; funext w; simp [CharTwo.add_self_eq_zero]
  · intro h
    have := congrArg (· + partialSyndrome C L y) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this

open Classical in
theorem solution {n : ℕ} (ρ P U : Op (Qubits n)) (C : Label n ≃ₗ[ZMod 2] Label n)
    (h : TargetSetup ρ P U C) (L : Submodule (ZMod 2) (Label n)) (hL : L ≤ labelSpace P) :
    collisionExcess (U * ρ * Uᴴ) C L =
        (∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          if x ≠ y ∧ partialSyndrome C L (x + y) = 0 then
            compProb (U * ρ * Uᴴ) x * compProb (U * ρ * Uᴴ) y else 0) ∧
      0 ≤ collisionExcess (U * ρ * Uᴴ) C L := by
  set σ := U * ρ * Uᴴ
  set p := compProb σ
  have hp : ∀ x, 0 ≤ p x := by
    intro x
    have hpsd : σ.PosSemidef := by
      have := h.1.1.mul_mul_conjTranspose_same U
      simpa [σ] using this
    have := hpsd.diag_nonneg (i := toQubits x)
    exact (Complex.nonneg_iff.1 this).1
  have hsq : ∀ s : L.map C.toLinearMap → ZMod 2,
      (∑ x : Fin n → ZMod 2, if partialSyndrome C L x = s then p x else 0) ^ 2 =
        ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          if partialSyndrome C L x = s ∧ partialSyndrome C L y = s then p x * p y else 0 := by
    intro s
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp_all
  have hmain : collisionExcess σ C L =
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          if x ≠ y ∧ partialSyndrome C L (x + y) = 0 then p x * p y else 0 := by
    unfold collisionExcess alpha
    rw [Finset.sum_congr rfl (fun s _ => by convert hsq s), Finset.sum_comm]
    have h1 : ∀ x : Fin n → ZMod 2,
        (∑ s : L.map C.toLinearMap → ZMod 2, ∑ y : Fin n → ZMod 2,
          if partialSyndrome C L x = s ∧ partialSyndrome C L y = s then p x * p y else 0) =
        ∑ y : Fin n → ZMod 2, if partialSyndrome C L (x + y) = 0 then p x * p y else 0 := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : partialSyndrome C L x = partialSyndrome C L y
      · rw [if_pos ((partialSyndrome_eq_iff C L x y).1 hxy),
          Finset.sum_eq_single (partialSyndrome C L x)]
        · simp [hxy]
        · intro b _ hb; rw [if_neg]; rintro ⟨h1, -⟩; exact hb h1.symm
        · simp
      · rw [if_neg (mt (partialSyndrome_eq_iff C L x y).2 hxy)]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg]; rintro ⟨h1, h2⟩; exact hxy (h1.trans h2.symm)
    simp_rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have h0 : partialSyndrome C L (x + x) = 0 := (partialSyndrome_eq_iff C L x x).1 rfl
    rw [if_pos h0, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_neg (by simp)]
    have : ∑ y ∈ Finset.univ.erase x,
        (if partialSyndrome C L (x + y) = 0 then p x * p y else 0) =
        ∑ y ∈ Finset.univ.erase x,
          (if x ≠ y ∧ partialSyndrome C L (x + y) = 0 then p x * p y else 0) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have : x ≠ y := fun e => (Finset.mem_erase.1 hy).1 e.symm
      simp [this]
    rw [this, sq]; ring
  refine ⟨hmain, ?_⟩
  rw [hmain]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (hp x) (hp y)
  · exact le_refl _
