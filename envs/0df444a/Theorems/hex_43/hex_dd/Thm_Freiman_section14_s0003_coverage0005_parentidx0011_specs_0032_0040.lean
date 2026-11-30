-- Prove2me | Theorems.hex_43.hex_dd.Thm_Freiman_section14_s0003_coverage0005_parentidx0011_specs_0032_0040
-- name    : Freiman.section14_s0003_coverage0005_parentidx0011_specs_0032_0040
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T14:17:54.668852+00:00
-- url     : https://prove2.me/theorems/43dd72c9-4631-42d3-96e0-96e8fea409c1
-- title:
--   Freiman.section14_s0003_coverage0005_parentidx0011_specs_0032_0040
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 3 11 gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_coverage0005_parentidx0011_specs_0032_0040 : ∀ gs ∈ (((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 3 11 gs.1 j := by sorry
