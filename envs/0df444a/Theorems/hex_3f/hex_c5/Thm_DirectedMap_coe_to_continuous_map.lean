-- Prove2me | Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
-- name    : DirectedMap.coe_to_continuous_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:15.545144+00:00
-- url     : https://prove2.me/theorems/3fc56829-ba92-55f5-8b2b-f9458e5c9b83
-- title:
--   Directed Map: coe to continuous map
-- statement:
--   The Directed Map construction uses the coe to continuous map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L65-L65
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L65-L65

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap

theorem DirectedMap.coe_to_continuous_map (f : D(α, β)) : ⇑f.toContinuousMap = f := by sorry

attribute [defeq] DirectedMap.coe_to_continuous_map
