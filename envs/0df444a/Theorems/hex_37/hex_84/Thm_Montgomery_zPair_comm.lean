-- Prove2me | Theorems.hex_37.hex_84.Thm_Montgomery_zPair_comm
-- name    : Montgomery.zPair_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:33:08.02889+00:00
-- url     : https://prove2.me/theorems/37843d72-37da-489e-8609-afa9f80d6cde
-- title:
--   Montgomery: z Pair comm
-- statement:
--   The Montgomery construction uses the z Pair comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L364-L369
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L364-L369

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

theorem Montgomery.zPair_comm (x y : V) : zPair r G x y = zPair r G y x := by sorry
