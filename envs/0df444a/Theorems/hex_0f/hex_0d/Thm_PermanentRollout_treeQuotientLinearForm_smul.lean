-- Prove2me | Theorems.hex_0f.hex_0d.Thm_PermanentRollout_treeQuotientLinearForm_smul
-- name    : PermanentRollout.treeQuotientLinearForm_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.904517+00:00
-- url     : https://prove2.me/theorems/0f0dccc7-cc16-4900-8fd9-d9966613429c
-- title:
--   PermanentRollout.treeQuotientLinearForm_smul
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.treeQuotientLinearForm_smul {r : ℕ}
    (a : ℂ) (vector : Fin r → ℂ) :
    treeQuotientLinearForm (fun row => a * vector row) =
      algebraMap ℂ (SquareZeroAlgebra r) a *
        treeQuotientLinearForm vector := by sorry
