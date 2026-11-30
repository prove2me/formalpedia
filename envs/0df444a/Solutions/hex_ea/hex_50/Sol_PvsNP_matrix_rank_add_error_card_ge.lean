-- Prove2me | solution 1 for PvsNP.matrix_rank_add_error_card_ge
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:56:06.227899+00:00
-- url     : https://prove2.me/submissions/a89751c9-c08b-4bc5-a862-1a5aaa4c7fcd

import Mathlib

set_option autoImplicit false

theorem solution {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    (base other : Matrix I J F) (errors : Finset (I × J))
    (independent : LinearIndependent F base.row)
    (covered : ∀ i j, base i j ≠ other i j → (i, j) ∈ errors) :
    Fintype.card I ≤ other.rank + errors.card := by
  classical
  let affected := errors.image Prod.fst
  let good := Finset.univ \ affected
  let small : Matrix ↥good J F := other.submatrix Subtype.val id
  have rows : small.row = fun i : ↥good => base.row i.val := by
    funext i j
    have untouched : i.val ∉ affected := (Finset.mem_sdiff.mp i.prop).2
    have agree : base i.val j = other i.val j := by
      by_contra different
      exact untouched (Finset.mem_image.mpr ⟨(i.val, j), covered _ _ different, rfl⟩)
    exact agree.symm
  have stillIndependent : LinearIndependent F small.row := by
    rw [rows]
    exact independent.comp Subtype.val Subtype.val_injective
  have lower : good.card ≤ other.rank := by
    rw [← Fintype.card_coe good, ← stillIndependent.rank_matrix]
    exact Matrix.rank_submatrix_le _ _ _
  have limited : affected.card ≤ errors.card := Finset.card_image_le
  have complement : good.card = Fintype.card I - affected.card := by
    simp [good, Finset.card_sdiff_of_subset (Finset.subset_univ affected)]
  omega

#print axioms solution
