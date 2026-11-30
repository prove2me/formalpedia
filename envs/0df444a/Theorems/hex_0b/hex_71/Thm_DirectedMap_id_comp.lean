-- Prove2me | Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
-- name    : DirectedMap.id_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:35.044523+00:00
-- url     : https://prove2.me/theorems/0b714c7e-1554-5a57-9eeb-d9f40b10cc66
-- title:
--   Directed Map: id comp
-- statement:
--   The Directed Map construction uses the id comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L100-L100
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L100-L100

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.id_comp (f : D(α, β)) : (DirectedMap.id β).comp f = f := by sorry
