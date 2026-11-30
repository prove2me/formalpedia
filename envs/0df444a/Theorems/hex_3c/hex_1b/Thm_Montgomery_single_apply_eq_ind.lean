-- Prove2me | Theorems.hex_3c.hex_1b.Thm_Montgomery_single_apply_eq_ind
-- name    : Montgomery.single_apply_eq_ind
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:19:53.589294+00:00
-- url     : https://prove2.me/theorems/3c1bfe5b-1598-42d5-addc-8e52877ed799
-- title:
--   Montgomery: single apply eq ind
-- statement:
--   The Montgomery construction uses the single apply eq ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L80-L83
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L80-L83

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.single_apply_eq_ind (T K : Finset V) :
    (Pi.single T (1 : ℝ) : Finset V → ℝ) K = ind (K = T) := by sorry
