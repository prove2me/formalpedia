-- Prove2me | Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
-- name    : DirectedMap.comp_assoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:17.525071+00:00
-- url     : https://prove2.me/theorems/3e7c4c7e-a958-58b0-bd0e-4da7f87bbe13
-- title:
--   Directed Map: comp assoc
-- statement:
--   The Directed Map construction uses the comp assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L98-L99
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L98-L99

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.comp_assoc (f : D(γ, δ)) (g : D(β, γ)) (h : D(α, β)) :
  (f.comp g).comp h = f.comp (g.comp h) := by sorry

attribute [defeq] DirectedMap.comp_assoc
