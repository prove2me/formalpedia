-- Prove2me | solution 1 for CatalyticQEC.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:31:07.671939+00:00
-- url     : https://prove2.me/submissions/2ee919f9-47cc-4a9b-96aa-31c9bbb52c7d

import Mathlib
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Lemma 2.5 (p. 16).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

open CatalyticQEC

/-- **Lemma 2.5** (p. 16), for arbitrary operators on a finite-dimensional space. (a) If every `A ∈ G'_0`
acts as a scalar on `C_0`, then every `U^{-1} A U` acts as the same scalar on `U^{-1}(C_0)`; (b) if `C_0` is
exactly the joint eigenspace `{ψ : A ψ = α_A ψ ∀ A ∈ G'_0}`, then `U^{-1}(C_0)` is exactly the joint
eigenspace `{ψ : U^{-1} A U ψ = α_A ψ ∀ A ∈ G'_0}`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (G' : Set (Matrix ι ι ℂ)) (C₀ : Submodule ℂ (ι → ℂ)) :
    ((∀ A ∈ G', ∃ a : ℂ, ∀ ψ ∈ C₀, A *ᵥ ψ = a • ψ) →
      ∀ A ∈ G', ∃ a : ℂ, ∀ ψ ∈ C₀.map (Matrix.toLin' (star U)), (star U * A * U) *ᵥ ψ = a • ψ) ∧
    (∀ a : Matrix ι ι ℂ → ℂ, (C₀ : Set (ι → ℂ)) = {ψ | ∀ A ∈ G', A *ᵥ ψ = a A • ψ} →
      ((C₀.map (Matrix.toLin' (star U)) : Submodule ℂ (ι → ℂ)) : Set (ι → ℂ)) =
        {ψ | ∀ A ∈ G', (star U * A * U) *ᵥ ψ = a A • ψ}) := by
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have h2 : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have key : ∀ (A : Matrix ι ι ℂ) (φ : ι → ℂ),
      (star U * A * U) *ᵥ (star U *ᵥ φ) = star U *ᵥ (A *ᵥ φ) := by
    intro A φ
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  have key2 : ∀ (A : Matrix ι ι ℂ) (ψ : ι → ℂ),
      A *ᵥ (U *ᵥ ψ) = U *ᵥ ((star U * A * U) *ᵥ ψ) := by
    intro A ψ
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2,
      Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · intro hA A hAG
    obtain ⟨a, ha⟩ := hA A hAG
    refine ⟨a, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    simp only [Matrix.toLin'_apply]
    rw [key, ha φ hφ, Matrix.mulVec_smul]
  · intro a hC
    ext ψ
    simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_setOf_eq, Matrix.toLin'_apply]
    constructor
    · rintro ⟨φ, hφ, rfl⟩ A hAG
      have hφ' : φ ∈ (C₀ : Set (ι → ℂ)) := hφ
      rw [hC, Set.mem_setOf_eq] at hφ'
      rw [key, hφ' A hAG, Matrix.mulVec_smul]
    · intro hψ
      refine ⟨U *ᵥ ψ, ?_, ?_⟩
      · have hmem : U *ᵥ ψ ∈ (C₀ : Set (ι → ℂ)) := by
          rw [hC, Set.mem_setOf_eq]
          intro A hAG
          rw [key2, hψ A hAG, Matrix.mulVec_smul]
        exact hmem
      · rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
