-- Prove2me | Theorems.hex_1e.hex_b8.Thm_Freiman_section14_s0003_coverage0002_all
-- name    : Freiman.section14_s0003_coverage0002_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T15:11:30.593071+00:00
-- url     : https://prove2.me/theorems/1eb8ec2d-d221-42a0-8ced-1830357acd3c
-- title:
--   Freiman.section14_s0003_coverage0002_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 3).plans.drop 2).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 3), section14Recorded section14Catalog 3 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 3 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_coverage0002_all : ∀ pl ∈ ((section14State section14Catalog 3).plans.drop 2).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 3), section14Recorded section14Catalog 3 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 3 b.branch gs.1 j := by sorry
