-- Prove2me | Theorems.hex_3f.hex_35.Thm_Freiman_section14_s0002_coverage0005_all
-- name    : Freiman.section14_s0002_coverage0005_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T08:15:33.031269+00:00
-- url     : https://prove2.me/theorems/3f35f966-76e9-47b4-b115-eb0ecb4f36a1
-- title:
--   Freiman.section14_s0002_coverage0005_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 2).plans.drop 5).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 2), section14Recorded section14Catalog 2 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 2 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_coverage0005_all : ∀ pl ∈ ((section14State section14Catalog 2).plans.drop 5).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 2), section14Recorded section14Catalog 2 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 2 b.branch gs.1 j := by sorry
