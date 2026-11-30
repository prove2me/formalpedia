-- Prove2me | Theorems.hex_2f.hex_7c.Thm_PermanentRollout_columnAssignmentExponent_equiv_apply
-- name    : PermanentRollout.columnAssignmentExponent_equiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.173076+00:00
-- url     : https://prove2.me/theorems/2f7c0824-a024-4628-b582-3f74b4b76f6e
-- title:
--   PermanentRollout.columnAssignmentExponent_equiv_apply
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.columnAssignmentExponent_equiv_apply {r k : ℕ}
    (rows : Finset (Fin r)) (rowEquiv : Fin k ≃ {row // row ∈ rows})
    (permutation : Equiv.Perm (Fin k)) :
    columnAssignmentExponent
      (fun column => (rowEquiv (permutation column)).val) =
        squareFreeExponent rows := by sorry
