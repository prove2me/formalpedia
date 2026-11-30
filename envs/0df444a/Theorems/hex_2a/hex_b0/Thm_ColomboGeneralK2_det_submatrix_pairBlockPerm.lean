-- Prove2me | Theorems.hex_2a.hex_b0.Thm_ColomboGeneralK2_det_submatrix_pairBlockPerm
-- name    : ColomboGeneralK2.det_submatrix_pairBlockPerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:49.557702+00:00
-- url     : https://prove2.me/theorems/2ab0efb7-a4bf-58d4-9918-456bfb1e0d38
-- title:
--   Colombo General K2: det submatrix pair Block Perm
-- statement:
--   Reordering the columns of a square matrix by whole pairs preserves its determinant.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L40-L44
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L40-L44

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.det_submatrix_pairBlockPerm {R : Type*} [CommRing R] {n : Nat}
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R) :
    (M.submatrix id (pairBlockPerm σ)).det = M.det := by sorry
