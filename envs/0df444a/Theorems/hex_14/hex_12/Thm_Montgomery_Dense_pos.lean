-- Prove2me | Theorems.hex_14.hex_12.Thm_Montgomery_Dense_pos
-- name    : Montgomery.Dense.pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:31:16.21957+00:00
-- url     : https://prove2.me/theorems/14124981-1c3e-5178-801c-f5cfbd25a5c2
-- title:
--   Dense: pos
-- statement:
--   The Dense construction uses the pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L45-L47
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L45-L47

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

theorem Montgomery.Dense.pos {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (x : V) : 0 < n := by sorry
