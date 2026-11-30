-- Prove2me | Theorems.hex_2e.hex_a1.Thm_SoficGroups_ThompsonFLocalWitness_rootRotation_action_zero_zero
-- name    : SoficGroups.ThompsonFLocalWitness.rootRotation_action_zero_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:32.70599+00:00
-- url     : https://prove2.me/theorems/2ea1a31b-d775-4b3e-b608-0d4e555cf8ad
-- title:
--   SoficGroups.ThompsonFLocalWitness.rootRotation_action_zero_zero
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.ThompsonFLocalWitness
open ThompsonPrefixInsertion

theorem SoficGroups.ThompsonFLocalWitness.rootRotation_action_zero_zero :
    PrefixWordAction rootRotation [0, 0] [0] := by sorry
