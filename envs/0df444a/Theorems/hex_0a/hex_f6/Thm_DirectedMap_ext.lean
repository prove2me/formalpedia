-- Prove2me | Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
-- name    : DirectedMap.ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:57.339123+00:00
-- url     : https://prove2.me/theorems/0af61dee-ccba-55c0-b2fa-e1b8af2e16bb
-- title:
--   Directed Map: ext
-- statement:
--   The Directed Map construction uses the ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L68-L68
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L68-L68

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap

theorem DirectedMap.ext {f g : D(α, β)} (h : ∀ x, f x = g x) : f = g := by sorry
