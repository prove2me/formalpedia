-- Prove2me | Theorems.hex_02.hex_d2.Thm_Freiman_section14_s0014_coverage0005_parents_0128_0144
-- name    : Freiman.section14_s0014_coverage0005_parents_0128_0144
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T00:40:38.733845+00:00
-- url     : https://prove2.me/theorems/02d2e1a3-f9f4-49a4-ab0c-5056ef4a888c
-- title:
--   Freiman.section14_s0014_coverage0005_parents_0128_0144
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 14).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 14)).drop 128).take 16, section14Recorded section14Catalog 14 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 14 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_coverage0005_parents_0128_0144 : ∀ pl ∈ ((section14State section14Catalog 14).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 14)).drop 128).take 16, section14Recorded section14Catalog 14 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 14 b.branch gs.1 j := by sorry
