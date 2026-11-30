-- Prove2me | Theorems.hex_3f.hex_5a.Thm_Freiman_section14_s0010_coverage0006_parents_0048_0064
-- name    : Freiman.section14_s0010_coverage0006_parents_0048_0064
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T16:20:58.158406+00:00
-- url     : https://prove2.me/theorems/3f5a4f3b-95c4-4477-90b8-7fb47f6c62d1
-- title:
--   Freiman.section14_s0010_coverage0006_parents_0048_0064
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 10).plans.drop 6).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 10)).drop 48).take 16, section14Recorded section14Catalog 10 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 10 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_coverage0006_parents_0048_0064 : ∀ pl ∈ ((section14State section14Catalog 10).plans.drop 6).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 10)).drop 48).take 16, section14Recorded section14Catalog 10 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 10 b.branch gs.1 j := by sorry
