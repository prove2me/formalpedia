-- Prove2me | Theorems.hex_41.hex_ea.Thm_Montgomery_restrF_liftF
-- name    : Montgomery.restrF_liftF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:00:55.060421+00:00
-- url     : https://prove2.me/theorems/41ea5980-43d9-4c0f-960a-17bf6d2729c4
-- title:
--   Montgomery: restr F lift F
-- statement:
--   The Montgomery construction uses the restr F lift F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L77-L84
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L77-L84

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}

theorem Montgomery.restrF_liftF (T : Finset {x // x ∈ U}) : restrF U (liftF U T) = T := by sorry
