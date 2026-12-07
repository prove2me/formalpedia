-- Prove2me | solution 2 for PebblingLean.Hypercube.card_vertex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:30.071425+00:00
-- url     : https://prove2.me/submissions/63647b85-34c2-49d5-91bc-743e8deb409a

module
public import Definitions.hex_5f.hex_8a.Def_LeanPool_PebblingLean_Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_00.hex_6f.Def_LeanPool_PebblingLean_Hypercube
set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
theorem solution (n : ℕ) : Fintype.card (HypercubeVertex n) = 2 ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
