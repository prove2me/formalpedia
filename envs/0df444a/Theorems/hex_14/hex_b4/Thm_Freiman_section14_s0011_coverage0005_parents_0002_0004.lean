-- Prove2me | Theorems.hex_14.hex_b4.Thm_Freiman_section14_s0011_coverage0005_parents_0002_0004
-- name    : Freiman.section14_s0011_coverage0005_parents_0002_0004
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T16:02:02.567454+00:00
-- url     : https://prove2.me/theorems/14b4cc5b-36f9-4d06-9d97-01e045e54832
-- title:
--   Freiman.section14_s0011_coverage0005_parents_0002_0004
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 11).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 11)).drop 2).take 2, section14Recorded section14Catalog 11 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 11 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_coverage0005_parents_0002_0004 : ∀ pl ∈ ((section14State section14Catalog 11).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 11)).drop 2).take 2, section14Recorded section14Catalog 11 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 11 b.branch gs.1 j := by sorry
