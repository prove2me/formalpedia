-- Prove2me | Theorems.hex_48.hex_5b.Thm_ColomboGeneralK2_det_submatrix_rowEquiv_pairBlockPerm
-- name    : ColomboGeneralK2.det_submatrix_rowEquiv_pairBlockPerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:08.443364+00:00
-- url     : https://prove2.me/theorems/485bc79e-6810-568b-a3a0-174b22c71f48
-- title:
--   Colombo General K2: det submatrix row Equiv pair Block Perm
-- statement:
--   The same determinant invariance after using any row equivalence.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L47-L54
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L47-L54

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.det_submatrix_rowEquiv_pairBlockPerm {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Nat}
    (row : (Fin n × Fin 2) ≃ ι) (σ : Equiv.Perm (Fin n))
    (M : Matrix ι (Fin n × Fin 2) R) :
    (M.submatrix row (pairBlockPerm σ)).det =
      (M.submatrix row id).det := by sorry
