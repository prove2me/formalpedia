-- Prove2me | Theorems.hex_32.hex_fb.Thm_NUS_mem_offSide
-- name    : NUS.mem_offSide
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:46:31.085803+00:00
-- url     : https://prove2.me/theorems/32fb318f-95db-4a25-9015-35c037a3832e
-- title:
--   NUS: mem off Side
-- statement:
--   The NUS construction uses the mem off Side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L729-L730
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L729-L730

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V]

theorem NUS.mem_offSide {σ : V → Bool} {v : V} : v ∈ offSide σ ↔ σ v = false := by sorry
