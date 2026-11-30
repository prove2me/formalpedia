-- Prove2me | Theorems.hex_22.hex_c0.Thm_mid_point_I
-- name    : mid_point_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:09:26.091143+00:00
-- url     : https://prove2.me/theorems/22c0b1a9-a59a-545e-82f8-f05ec270ed8a
-- title:
--   mid point I: mid point I
-- statement:
--   For any two natural numbers `i n : ℕ` with `i < n`, we have that
--   `(2i+1)/(2n)` is contained in unit interval
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L30-L40
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L30-L40

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
set_option autoImplicit true
universe u
open scoped unitInterval

theorem mid_point_I {i n : ℕ} (hi : i < n) : (2 * i + 1 : ℝ)/(2 * n : ℝ) ∈ I := by sorry
