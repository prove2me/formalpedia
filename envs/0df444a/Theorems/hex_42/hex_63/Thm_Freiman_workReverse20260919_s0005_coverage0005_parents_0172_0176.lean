-- Prove2me | Theorems.hex_42.hex_63.Thm_Freiman_workReverse20260919_s0005_coverage0005_parents_0172_0176
-- name    : Freiman.workReverse20260919_s0005_coverage0005_parents_0172_0176
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T04:42:26.962288+00:00
-- url     : https://prove2.me/theorems/4263b002-7c03-4ce1-97f4-21453afbaff2
-- title:
--   Freiman.workReverse20260919_s0005_coverage0005_parents_0172_0176
-- statement:
--   Exact original four-parent assertion; inexpensive proofs and intermediate joins inlined, only four checked strict specification children retained.
--
--   ∀ pl ∈ ((section14State section14Catalog 5).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 5)).drop 172).take 4, section14Recorded section14Catalog 5 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 5 b.branch gs.1 j
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0005_coverage0005_parents_0172_0176 : ∀ pl ∈ ((section14State section14Catalog 5).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 5)).drop 172).take 4, section14Recorded section14Catalog 5 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 5 b.branch gs.1 j := by sorry
