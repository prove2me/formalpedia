-- Prove2me | Theorems.hex_48.hex_4f.Thm_Montgomery_liftF_restrF
-- name    : Montgomery.liftF_restrF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:16.22785+00:00
-- url     : https://prove2.me/theorems/484f5198-e5ce-4615-8f33-6beec844b6c8
-- title:
--   Montgomery: lift F restr F
-- statement:
--   The Montgomery construction uses the lift F restr F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L68-L75
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L68-L75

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

theorem Montgomery.liftF_restrF {T : Finset V} (hT : T ⊆ U) : liftF U (restrF U T) = T := by sorry
