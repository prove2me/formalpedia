-- Prove2me | Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
-- name    : DirectedMap.coe_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:15.646673+00:00
-- url     : https://prove2.me/theorems/06c35dee-a4e5-5538-a716-e138e21b7cf7
-- title:
--   Directed Map: coe coe
-- statement:
--   The Directed Map construction uses the coe coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L66-L66
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L66-L66

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap

theorem DirectedMap.coe_coe {F : Type*} [FunLike F α β] [DirectedMapClass F α β] (f : F) : ⇑(f : D(α, β)) = f := by sorry

attribute [defeq] DirectedMap.coe_coe
