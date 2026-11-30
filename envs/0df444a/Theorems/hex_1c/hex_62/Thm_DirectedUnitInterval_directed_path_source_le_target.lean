-- Prove2me | Theorems.hex_1c.hex_62.Thm_DirectedUnitInterval_directed_path_source_le_target
-- name    : DirectedUnitInterval.directed_path_source_le_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:19:20.99396+00:00
-- url     : https://prove2.me/theorems/1c62c855-9166-530e-ba0a-628cf67e14cb
-- title:
--   Directed Unit Interval: directed path source le target
-- statement:
--   The source of a directed path on I is `≤` than its target
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_unit_interval.lean#L58-L59
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_unit_interval.lean#L58-L59

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
set_option autoImplicit true
open scoped unitInterval
universe u
open DirectedUnitInterval

theorem DirectedUnitInterval.directed_path_source_le_target {t₀ t₁ : I} {γ : Path t₀ t₁} (γ_dipath : IsDipath γ) : t₀ ≤ t₁ := by sorry
