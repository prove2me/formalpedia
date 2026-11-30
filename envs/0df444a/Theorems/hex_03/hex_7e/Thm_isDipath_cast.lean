-- Prove2me | Theorems.hex_03.hex_7e.Thm_isDipath_cast
-- name    : isDipath_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:07:52.41353+00:00
-- url     : https://prove2.me/theorems/037ea84e-0a56-5829-8b60-2bf1aa983f88
-- title:
--   is Dipath cast: is Dipath cast
-- statement:
--   Casting a path that is directed into another path gives another directed path
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_space.lean#L52-L55
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_space.lean#L52-L55

import Mathlib.Topology.Connected.PathConnected
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
set_option autoImplicit true
universe u
open scoped unitInterval
variable {α : Type u} {x y z : α} [DirectedSpace α] {γ : Path x y}  {γ' : Path y z} {t₀ t₁ : I} {f : Path t₀ t₁}

theorem isDipath_cast {x y x' y' : α} (γ : Path x y) (hx : x' = x) (hy : y' = y) (hγ : IsDipath γ) :
  IsDipath (γ.cast hx hy) := by sorry
