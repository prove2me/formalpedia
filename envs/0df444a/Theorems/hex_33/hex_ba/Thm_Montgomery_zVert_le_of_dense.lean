-- Prove2me | Theorems.hex_33.hex_ba.Thm_Montgomery_zVert_le_of_dense
-- name    : Montgomery.zVert_le_of_dense
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:59:43.473987+00:00
-- url     : https://prove2.me/theorems/33ba678a-84b1-44ca-b117-000115d89813
-- title:
--   Montgomery: z Vert le of dense
-- statement:
--   The cliques through a vertex are at most `2k/n`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L191-L219
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L191-L219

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

theorem Montgomery.zVert_le_of_dense {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hr : 3 ≤ r)
    (hδ8 : δ * (8 * r) ≤ 1) (hδ9 : 9 * (δ * r) ≤ 1) (x : V) :
    (zVert r G x : ℝ) ≤ 2 * (k G part univ / n) := by sorry
