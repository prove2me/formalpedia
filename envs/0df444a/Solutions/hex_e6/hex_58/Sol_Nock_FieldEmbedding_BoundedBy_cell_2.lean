-- Prove2me | solution 2 for Nock.FieldEmbedding.BoundedBy_cell
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:06.99981+00:00
-- url     : https://prove2.me/submissions/c462578b-7857-4d30-a18d-f63998078fcb

module
public import Definitions.hex_63.hex_58.Def_LeanPool_PureNock_Reference
public import Mathlib.Data.ZMod.Basic
public import Definitions.hex_31.hex_77.Def_LeanPool_PureNock_ModularEval
set_option autoImplicit true
@[expose] public section
public section
open Nock Nock.FieldEmbedding
open Nock Nock.Noun
theorem solution {q : ℕ} {l r : Noun} :
    BoundedBy q (.cell l r) ↔ BoundedBy q l ∧ BoundedBy q r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
