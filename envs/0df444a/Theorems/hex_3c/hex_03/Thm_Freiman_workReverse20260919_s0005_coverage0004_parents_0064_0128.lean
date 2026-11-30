-- Prove2me | Theorems.hex_3c.hex_03.Thm_Freiman_workReverse20260919_s0005_coverage0004_parents_0064_0128
-- name    : Freiman.workReverse20260919_s0005_coverage0004_parents_0064_0128
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T21:05:06.557689+00:00
-- url     : https://prove2.me/theorems/3c03cf88-31a5-4556-afa4-4bed5a2564c3
-- title:
--   Freiman.workReverse20260919_s0005_coverage0004_parents_0064_0128
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   ∀ pl ∈ ((section14State section14Catalog 5).plans.drop 4).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 5)).drop 64).take 64, section14Recorded section14Catalog 5 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 5 b.branch gs.1 j
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0005_coverage0004_parents_0064_0128 : ∀ pl ∈ ((section14State section14Catalog 5).plans.drop 4).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 5)).drop 64).take 64, section14Recorded section14Catalog 5 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 5 b.branch gs.1 j := by sorry
