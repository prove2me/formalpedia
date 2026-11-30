-- Prove2me | Theorems.hex_44.hex_42.Thm_Path_extend_extends
-- name    : Path.extend_extends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:07:56.894036+00:00
-- url     : https://prove2.me/theorems/4442e027-396c-5af7-8b43-129aeba7e65e
-- title:
--   Path: extend extends
-- statement:
--   Compatibility name for the unit-interval endpoint lemma used by the source port.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_space.lean#L6-L8
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_space.lean#L6-L8

import Mathlib.Topology.Connected.PathConnected
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
set_option autoImplicit true
open Path

theorem Path.extend_extends {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ.extend t = γ ⟨t, ht⟩ := by sorry
