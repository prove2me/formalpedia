-- Prove2me | Theorems.hex_1b.hex_ef.Thm_PermanentRollout_separatedBlockCriticalCoordinateRing_ringKrullDim_le_incidence
-- name    : PermanentRollout.separatedBlockCriticalCoordinateRing_ringKrullDim_le_incidence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:40.650338+00:00
-- url     : https://prove2.me/theorems/1befdb93-a39f-4c83-a751-865b6ddb8af6
-- title:
--   PermanentRollout.separatedBlockCriticalCoordinateRing_ringKrullDim_le_incidence
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
noncomputable section

theorem PermanentRollout.separatedBlockCriticalCoordinateRing_ringKrullDim_le_incidence
    (b t s d : ℕ) (weight : Fin b → ℂ)
    (hw : ∀ h, weight h ≠ 0) (hd : 0 < d) :
    ringKrullDim (SeparatedBlockCriticalCoordinateRing
      b t s d weight) ≤
      ringKrullDim (BlockIncidenceCoordinateRing b t s d) := by sorry
