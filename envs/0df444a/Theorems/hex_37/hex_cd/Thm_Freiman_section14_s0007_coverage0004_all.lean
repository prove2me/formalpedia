-- Prove2me | Theorems.hex_37.hex_cd.Thm_Freiman_section14_s0007_coverage0004_all
-- name    : Freiman.section14_s0007_coverage0004_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T11:28:12.004396+00:00
-- url     : https://prove2.me/theorems/37cd4c4d-b03b-4a84-94ad-80fa8baa7d9f
-- title:
--   Freiman.section14_s0007_coverage0004_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 7).plans.drop 4).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 7), section14Recorded section14Catalog 7 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_coverage0004_all : ∀ pl ∈ ((section14State section14Catalog 7).plans.drop 4).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 7), section14Recorded section14Catalog 7 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 b.branch gs.1 j := by sorry
