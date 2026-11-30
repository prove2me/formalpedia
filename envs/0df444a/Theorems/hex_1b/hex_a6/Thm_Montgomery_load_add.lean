-- Prove2me | Theorems.hex_1b.hex_a6.Thm_Montgomery_load_add
-- name    : Montgomery.load_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:42.059822+00:00
-- url     : https://prove2.me/theorems/1ba6786d-ca85-485e-bc92-34a6febcb42f
-- title:
--   Montgomery: load add
-- statement:
--   The Montgomery construction uses the load add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L65-L67
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L65-L67

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.load_add (ψ φ : Finset V → ℝ) (p q : V) :
    load r G (ψ + φ) p q = load r G ψ p q + load r G φ p q := by sorry
