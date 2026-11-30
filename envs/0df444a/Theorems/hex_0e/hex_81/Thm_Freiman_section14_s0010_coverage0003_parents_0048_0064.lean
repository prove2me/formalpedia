-- Prove2me | Theorems.hex_0e.hex_81.Thm_Freiman_section14_s0010_coverage0003_parents_0048_0064
-- name    : Freiman.section14_s0010_coverage0003_parents_0048_0064
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T15:58:08.609979+00:00
-- url     : https://prove2.me/theorems/0e81c41c-4f8c-4e5a-92a5-42a879296fb2
-- title:
--   Freiman.section14_s0010_coverage0003_parents_0048_0064
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 10).plans.drop 3).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 10)).drop 48).take 16, section14Recorded section14Catalog 10 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 10 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_coverage0003_parents_0048_0064 : ∀ pl ∈ ((section14State section14Catalog 10).plans.drop 3).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 10)).drop 48).take 16, section14Recorded section14Catalog 10 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 10 b.branch gs.1 j := by sorry
