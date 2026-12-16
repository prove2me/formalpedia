-- Prove2me | solution 1 for Liu2026.frame_exists
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:37:49.556028+00:00
-- url     : https://prove2.me/submissions/2fa5751a-8599-41fe-b76c-14fb6066177f

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem frame_exists_arch (n : ℕ) (hn : 2 ≤ n) : ∃ Q : Matrix (Fin n) (Fin 2) ℂ, IsFrame Q := by
  refine ⟨(1 : Matrix (Fin n) (Fin n) ℂ).submatrix id (Fin.castLE hn), ?_⟩
  unfold IsFrame
  rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    conjTranspose_one, Matrix.one_mul]
  exact Matrix.submatrix_one _ (Fin.castLE_injective hn)


end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (n : ℕ) (hn : 2 ≤ n) : ∃ Q : Matrix (Fin n) (Fin 2) ℂ, IsFrame Q := by
  apply Liu2026.frame_exists_arch <;> assumption
