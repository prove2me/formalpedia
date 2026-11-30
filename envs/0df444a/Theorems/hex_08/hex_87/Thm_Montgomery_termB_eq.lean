-- Prove2me | Theorems.hex_08.hex_87.Thm_Montgomery_termB_eq
-- name    : Montgomery.termB_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:56.640869+00:00
-- url     : https://prove2.me/theorems/0887c4fb-bd48-4b3d-9639-b368025f3b3b
-- title:
--   Montgomery: term B eq
-- statement:
--   The Montgomery construction uses the term B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L98-L99
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L98-L99

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.termB_eq (u : V) (p : V × V × ℝ) :
    termB u p = p.2.2 * (ind (u = p.1) - ind (u = p.2.1)) := by sorry
