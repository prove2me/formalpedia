-- Prove2me | solution 1 for IDPDilation.dual_treedepth_nnz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:29.629646+00:00
-- url     : https://prove2.me/submissions/51dc0aee-a890-4470-899d-dfe295080b90

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation.TDAux.NZ

theorem col_nnz {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) {d : ℕ} {S : Finset ρ}
    (h : DualTDLe A d S) (j : τ) : (S.filter (fun i => A i j ≠ 0)).card ≤ d := by
  induction h with
  | empty d => simp
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    by_cases hx : ∃ i ∈ S, A i j ≠ 0
    · obtain ⟨i, hi, hij⟩ := hx
      have hT0 : T.filter (fun i => A i j ≠ 0) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro i' hi'
        rcases hsep i hi i' hi' j with h | h
        · exact absurd h hij
        · simp [h]
      rw [Finset.filter_union, hT0, Finset.union_empty]; exact ih1
    · push_neg at hx
      have hS0 : S.filter (fun i => A i j ≠ 0) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro i hi; simp [hx i hi]
      rw [Finset.filter_union, hS0, Finset.empty_union]; exact ih2
  | remove d S i hi _ ih =>
    rw [Finset.filter_insert]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · omega

theorem nnz_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℕ)
    (h : DualTDLe A d Finset.univ) :
    ((Finset.univ : Finset (Fin m × Fin n)).filter (fun ij => A ij.1 ij.2 ≠ 0)).card ≤ d * n := by
  classical
  have : ((Finset.univ : Finset (Fin m × Fin n)).filter (fun ij => A ij.1 ij.2 ≠ 0)).card =
      ∑ j : Fin n, ((Finset.univ : Finset (Fin m)).filter (fun i => A i j ≠ 0)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.card_filter]
  rw [this]
  calc ∑ j : Fin n, ((Finset.univ : Finset (Fin m)).filter (fun i => A i j ≠ 0)).card
      ≤ ∑ _j : Fin n, d := Finset.sum_le_sum fun j _ => col_nnz A h j
    _ = d * n := by simp [mul_comm]

end IDPDilation.TDAux.NZ

open IDPDilation in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℕ)
    (h : DualTDLe A d Finset.univ) :
    (∀ j, ((Finset.univ : Finset (Fin m)).filter (fun i => A i j ≠ 0)).card ≤ d) ∧
    ((Finset.univ : Finset (Fin m × Fin n)).filter (fun ij => A ij.1 ij.2 ≠ 0)).card ≤ d * n :=
  ⟨fun j => IDPDilation.TDAux.NZ.col_nnz A h j, IDPDilation.TDAux.NZ.nnz_le A d h⟩
