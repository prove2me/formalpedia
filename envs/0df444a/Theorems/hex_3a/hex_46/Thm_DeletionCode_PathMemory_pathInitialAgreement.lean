-- Prove2me | Theorems.hex_3a.hex_46.Thm_DeletionCode_PathMemory_pathInitialAgreement
-- name    : DeletionCode.PathMemory.pathInitialAgreement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T05:13:50.828423+00:00
-- url     : https://prove2.me/theorems/3a468656-fb89-4c47-8142-4b64f3cf4d20
-- title:
--   Path Memory: path Initial Agreement
-- statement:
--   The two actual paths share their entire initial de Bruijn vertex.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/PathMemory.lean#L125-L136
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/PathMemory.lean#L125-L136

import Definitions.hex_be.hex_d7.Def_DeletionCode_HeaderRecovery
import Definitions.hex_30.hex_11.Def_DeletionCode_PartialWords
import Definitions.hex_40.hex_78.Def_DeletionCode_SelectedWindows
import Definitions.hex_89.hex_e8.Def_DeletionCode_PathMemory
set_option autoImplicit true
open DeletionCode DeletionCode.PathMemory
open Windows HeaderRecovery PartialWords SelectedWindows

theorem DeletionCode.PathMemory.pathInitialAgreement (k : ℕ) (h : Header) (long : Letters) :
    Agree (negativePath k h long) 0 (positivePath k h long) 0 (windowLength k - 1) := by sorry
