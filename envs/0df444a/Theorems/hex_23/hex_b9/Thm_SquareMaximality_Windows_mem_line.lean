-- Prove2me | Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
-- name    : SquareMaximality.Windows.mem_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:17.264325+00:00
-- url     : https://prove2.me/theorems/23b9940c-2fe8-5274-8a1f-ff4b6a20c119
-- title:
--   Windows: mem line
-- statement:
--   The Windows construction uses the mem line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L58-L59
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L58-L59

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.mem_line {L x : ℕ} : x ∈ line L ↔ x ≤ L := by sorry
