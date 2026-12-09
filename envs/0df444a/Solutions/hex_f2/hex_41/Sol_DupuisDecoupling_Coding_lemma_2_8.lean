-- Prove2me | solution 1 for DupuisDecoupling.Coding.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:26:10.208221+00:00
-- url     : https://prove2.me/submissions/47f24e6d-5eb1-486f-963d-3c606c109347

import Mathlib
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic

open Matrix
open scoped Kronecker

open DupuisDecoupling.Coding in
theorem solution {a a' b : Type} [Fintype a] [Fintype a'] [DecidableEq a'] (e : a ≃ a')
    (ψ : a × b → ℂ) :
    ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) • ((op ψ ⊗ₖ (1 : Matrix a' a' ℂ)) *ᵥ maxEntVec e) =
      fun p : b × a' => ψ (e.symm p.2, p.1) := by
  funext p
  obtain ⟨j, k⟩ := p
  have hpos : (0 : ℝ) < Real.sqrt (Fintype.card a) := by
    haveI : Nonempty a := ⟨e.symm k⟩
    exact Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hne : ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have h1 : ((op ψ ⊗ₖ (1 : Matrix a' a' ℂ)) *ᵥ maxEntVec e) (j, k)
      = ∑ i, ψ (i, j) * maxEntVec e (i, k) := by
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply, op, of_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  simp only [Pi.smul_apply, smul_eq_mul, h1]
  rw [Finset.sum_eq_single (e.symm k)]
  · simp only [maxEntVec, Equiv.apply_symm_apply, if_true]
    field_simp
  · intro i _ hi
    have : e i ≠ k := by
      intro h; apply hi; rw [← h]; simp
    simp [maxEntVec, this]
  · simp
