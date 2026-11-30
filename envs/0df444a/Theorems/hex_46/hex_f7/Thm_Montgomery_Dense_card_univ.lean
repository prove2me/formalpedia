-- Prove2me | Theorems.hex_46.hex_f7.Thm_Montgomery_Dense_card_univ
-- name    : Montgomery.Dense.card_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:51:02.25872+00:00
-- url     : https://prove2.me/theorems/46f75176-f935-5be1-97db-187dd4ebc065
-- title:
--   Dense: card univ
-- statement:
--   `#V = rn`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L120-L126
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L120-L126

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.Dense.card_univ {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) : Fintype.card V = r * n := by sorry
