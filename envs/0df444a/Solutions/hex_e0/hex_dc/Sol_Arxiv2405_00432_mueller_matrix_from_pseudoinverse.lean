-- Prove2me | solution 1 for Arxiv2405_00432.mueller_matrix_from_pseudoinverse
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T15:13:23.834694+00:00
-- url     : https://prove2.me/submissions/b317940c-c164-4268-80bf-10d89a99406a

import Mathlib
import Definitions.hex_ae.hex_09.Def_Arxiv2405_00432_Basic

open Matrix
open Arxiv2405_00432
theorem solution {N : ℕ} (M : Matrix (Fin 4) (Fin 4) ℝ)
    (Sin Sout : Matrix (Fin 4) (Fin N) ℝ) (hlin : Sout = M * Sin) :
    (IsUnit (Sin * Sinᵀ).det ↔ HasFourIndependentStates Sin) ∧
    (HasFourIndependentStates Sin →
      Sin * rightPseudoInv Sin = 1 ∧ M = Sout * rightPseudoInv Sin) := by
  have hrank : IsUnit (Sin * Sinᵀ).det ↔
      Module.finrank ℝ (Submodule.span ℝ (Set.range Sin.col)) = 4 := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit,
      linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_self_mul_transpose, Matrix.rank_eq_finrank_span_cols, Fintype.card_fin, eq_comm]
  have hiff : IsUnit (Sin * Sinᵀ).det ↔ HasFourIndependentStates Sin := by
    rw [hrank]
    constructor
    · intro h4
      obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ Sin.col
      have : Finite κ := Finite.of_injective a ha
      have : Fintype κ := Fintype.ofFinite κ
      have hcard : Fintype.card κ = 4 := by
        rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hsp, h4]
      let e : Fin 4 ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
      refine ⟨a ∘ e, ?_⟩
      exact hli.comp e e.injective
    · rintro ⟨c, hc⟩
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun k : Fin 4 => fun i : Fin 4 => Sin i (c k)))) = 4 := by
        have := linearIndependent_iff_card_eq_finrank_span.mp hc
        rw [Fintype.card_fin, Set.finrank] at this
        exact this.symm
      apply le_antisymm
      · calc Module.finrank ℝ (Submodule.span ℝ (Set.range Sin.col))
            ≤ Module.finrank ℝ (Fin 4 → ℝ) := Submodule.finrank_le _
          _ = 4 := by simp
      · refine le_of_eq_of_le h1.symm ?_
        apply Submodule.finrank_mono
        apply Submodule.span_mono
        rintro _ ⟨k, rfl⟩
        exact ⟨c k, rfl⟩
  refine ⟨hiff, fun h => ?_⟩
  have hdet : IsUnit (Sin * Sinᵀ).det := hiff.2 h
  have h1 : Sin * rightPseudoInv Sin = 1 := by
    unfold rightPseudoInv
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  refine ⟨h1, ?_⟩
  rw [hlin, Matrix.mul_assoc, h1, Matrix.mul_one]


