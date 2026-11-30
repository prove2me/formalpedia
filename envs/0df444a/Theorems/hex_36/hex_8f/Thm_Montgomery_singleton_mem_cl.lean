-- Prove2me | Theorems.hex_36.hex_8f.Thm_Montgomery_singleton_mem_cl
-- name    : Montgomery.singleton_mem_cl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:11:25.836297+00:00
-- url     : https://prove2.me/theorems/368f7ef1-e296-584f-bb42-47be312f95aa
-- title:
--   Montgomery: singleton mem cl
-- statement:
--   The Montgomery construction uses the singleton mem cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L135-L138
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L135-L138

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.singleton_mem_cl (hG : IsPartite G part) (z : V) :
    ({z} : Finset V) ∈ cl G part {part z} := by sorry
