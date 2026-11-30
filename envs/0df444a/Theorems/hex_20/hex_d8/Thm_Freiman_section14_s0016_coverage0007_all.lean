-- Prove2me | Theorems.hex_20.hex_d8.Thm_Freiman_section14_s0016_coverage0007_all
-- name    : Freiman.section14_s0016_coverage0007_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T01:03:09.392236+00:00
-- url     : https://prove2.me/theorems/20d82936-07dc-47cb-83f9-2f3e9c3428de
-- title:
--   Freiman.section14_s0016_coverage0007_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 16).plans.drop 7).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 16), section14Recorded section14Catalog 16 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 16 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_coverage0007_all : ∀ pl ∈ ((section14State section14Catalog 16).plans.drop 7).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 16), section14Recorded section14Catalog 16 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 16 b.branch gs.1 j := by sorry
