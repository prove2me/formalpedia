-- Prove2me | Theorems.hex_27.hex_c1.Thm_Freiman_section14_s0015_coverage0005_parents_0010_0011
-- name    : Freiman.section14_s0015_coverage0005_parents_0010_0011
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T19:10:29.696337+00:00
-- url     : https://prove2.me/theorems/27c18961-5163-419a-a82c-aa24717fd04f
-- title:
--   Freiman.section14_s0015_coverage0005_parents_0010_0011
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 15).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 15)).drop 10).take 1, section14Recorded section14Catalog 15 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 15 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_coverage0005_parents_0010_0011 : ∀ pl ∈ ((section14State section14Catalog 15).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 15)).drop 10).take 1, section14Recorded section14Catalog 15 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 15 b.branch gs.1 j := by sorry
