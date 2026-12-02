-- Prove2me | Theorems.hex_43.hex_20.Thm_GrushkoNeumann_Solution_rank_freeProduct_eq_add
-- name    : GrushkoNeumann.Solution.rank_freeProduct_eq_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:38:14.068174+00:00
-- url     : https://prove2.me/theorems/4320610e-6ca1-54a7-95cc-2da0d567b03c
-- title:
--   Solution: rank free Product eq add
-- statement:
--   The Solution construction uses the rank free Product eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/Solution.lean#L15-L18
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/Solution.lean#L15-L18

import Definitions.hex_81.hex_0b.Def_GrushkoNeumann
import Definitions.hex_1f.hex_e2.Def_GrushkoNeumann_Solution
import Theorems.hex_fc.hex_5a.Thm_GrushkoNeumann_rank_freeProduct_eq_add
import Theorems.hex_8c.hex_45.Thm_MarshallHall_rank_freeProduct_eq_add

set_option autoImplicit true
open Monoid.Coprod
universe u

theorem GrushkoNeumann.Solution.rank_freeProduct_eq_add {G H : Type u} [Group G] [Group H]
    [Group.FG G] [Group.FG H] :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H := by sorry

alias «rank_freeProduct_eq_add» := GrushkoNeumann.Solution.rank_freeProduct_eq_add
