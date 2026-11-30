-- Prove2me | Theorems.hex_06.hex_cf.Thm_Montgomery_eBetween_comm
-- name    : Montgomery.eBetween_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:02:58.974234+00:00
-- url     : https://prove2.me/theorems/06cf31d7-d11e-4694-a052-159632cdf6f5
-- title:
--   Montgomery: e Between comm
-- statement:
--   The Montgomery construction uses the e Between comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L45-L47
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L45-L47

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.eBetween_comm (i j : Fin r) : eBetween G part i j = eBetween G part j i := by sorry
