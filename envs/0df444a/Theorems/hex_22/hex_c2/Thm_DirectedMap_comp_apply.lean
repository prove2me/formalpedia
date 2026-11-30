-- Prove2me | Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
-- name    : DirectedMap.comp_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:15.696109+00:00
-- url     : https://prove2.me/theorems/22c2207b-93f3-5358-86f2-658ca6fb21c0
-- title:
--   Directed Map: comp apply
-- statement:
--   The Directed Map construction uses the comp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L97-L97
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L97-L97

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.comp_apply (f : D(β, γ)) (g : D(α, β)) (a : α) : f.comp g a = f (g a) := by sorry

attribute [defeq] DirectedMap.comp_apply
