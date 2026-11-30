-- Prove2me | Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
-- name    : DirectedMap.const_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:15.598521+00:00
-- url     : https://prove2.me/theorems/1f2c8eb8-ab94-54fe-9613-7600a7360715
-- title:
--   Directed Map: const apply
-- statement:
--   The Directed Map construction uses the const apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L95-L95
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L95-L95

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.const_apply (b : β) (a : α) : const α b a = b := by sorry

attribute [defeq] DirectedMap.const_apply
