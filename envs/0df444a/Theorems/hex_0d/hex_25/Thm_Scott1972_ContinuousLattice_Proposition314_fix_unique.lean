-- Prove2me | Theorems.hex_0d.hex_25.Thm_Scott1972_ContinuousLattice_Proposition314_fix_unique
-- name    : Scott1972.ContinuousLattice.Proposition314.fix_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:37:54.546105+00:00
-- url     : https://prove2.me/theorems/0d257b92-6a8c-52ac-9039-5fe35aaf840b
-- title:
--   Proposition314: fix unique
-- statement:
--   Uniqueness: any value that is a fixed point of `f` and below every pre-fixed point equals
--   `fix f` (the least fixed point is unique).
--
--   Source: https://github.com/catskillsresearch/scott1972/blob/278ba1745b6fb023fc3e9ffe53b7106ce60222c1/Scott1972/ContinuousLattice/FunctionSpaces.lean#L1734-L1736
-- source:
--   https://github.com/catskillsresearch/scott1972/blob/278ba1745b6fb023fc3e9ffe53b7106ce60222c1/Scott1972/ContinuousLattice/FunctionSpaces.lean#L1734-L1736

import Definitions.hex_9f.hex_e3.Def_Scott1972_ContinuousLattice_ScottMaps
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.FixedPoints
import Definitions.hex_83.hex_2a.Def_Scott1972_ContinuousLattice_FunctionSpaces
set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
open Set Topology TopologicalSpace
universe u v
variable {X Y D D' D'' D₀ D₀' D₁ D₁' : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y]
variable [CompleteLattice D] [CompleteLattice D'] [CompleteLattice D'']
variable [CompleteLattice D₀] [CompleteLattice D₀'] [CompleteLattice D₁] [CompleteLattice D₁']
open Scott1972.ContinuousLattice.Proposition314

theorem Scott1972.ContinuousLattice.Proposition314.fix_unique {f : ScottMap D D} {a : D} (hfix : (f : D → D) a = a)
    (hleast : ∀ x, (f : D → D) x ≤ x → a ≤ x) : a = fix f := by sorry
