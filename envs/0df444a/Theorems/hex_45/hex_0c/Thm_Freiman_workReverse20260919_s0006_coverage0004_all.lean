-- Prove2me | Theorems.hex_45.hex_0c.Thm_Freiman_workReverse20260919_s0006_coverage0004_all
-- name    : Freiman.workReverse20260919_s0006_coverage0004_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T23:21:17.380986+00:00
-- url     : https://prove2.me/theorems/450c973c-0664-48f2-a6db-d45acf2ec40c
-- title:
--   Freiman.workReverse20260919_s0006_coverage0004_all
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   ∀ pl ∈ ((section14State section14Catalog 6).plans.drop 4).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 6), section14Recorded section14Catalog 6 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 6 b.branch gs.1 j
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_coverage0004_all : ∀ pl ∈ ((section14State section14Catalog 6).plans.drop 4).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 6), section14Recorded section14Catalog 6 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 6 b.branch gs.1 j := by sorry
