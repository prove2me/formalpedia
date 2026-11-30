-- Prove2me | Theorems.hex_28.hex_0b.Thm_DeletionCode_PaperParameters_eventually_three_le_n
-- name    : DeletionCode.PaperParameters.eventually_three_le_n
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T05:46:41.592224+00:00
-- url     : https://prove2.me/theorems/280be295-bc6f-48ca-babf-57f8b12b9f18
-- title:
--   Paper Parameters: eventually three le n
-- statement:
--   The Paper Parameters construction uses the eventually three le n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/PaperParameters.lean#L67-L67
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/PaperParameters.lean#L67-L67

import Definitions.hex_20.hex_b6.Def_DeletionCode_UniqueWordParameters
import Definitions.hex_be.hex_d7.Def_DeletionCode_HeaderRecovery
import Mathlib.Analysis.Asymptotics.Defs
import Definitions.hex_1f.hex_93.Def_DeletionCode_PaperParameters
set_option autoImplicit true
open DeletionCode DeletionCode.PaperParameters
open Filter Asymptotics
open scoped Topology

theorem DeletionCode.PaperParameters.eventually_three_le_n : ∀ᶠ n : ℕ in atTop, 3 ≤ n := by sorry
