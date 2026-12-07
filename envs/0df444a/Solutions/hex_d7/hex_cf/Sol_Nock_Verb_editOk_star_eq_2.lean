-- Prove2me | solution 2 for Nock.Verb.editOk_star_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:58.147841+00:00
-- url     : https://prove2.me/submissions/114a794c-b47c-4d62-915f-67165fde9743

module
public import Definitions.hex_69.hex_bb.Def_LeanPool_PureNock_Verb
public import Definitions.hex_23.hex_be.Def_LeanPool_PureNock_Semantics
public import Definitions.hex_fe.hex_1a.Def_LeanPool_PureNock_Agreement
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
theorem solution {l r} : editOk (.node .star l r) = (editOk l && editOk r) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
