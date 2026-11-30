-- Prove2me | Theorems.hex_0e.hex_b1.Thm_Freiman_section14_s0015_coverage0005_parentidx0010_specs_0048_0056
-- name    : Freiman.section14_s0015_coverage0005_parentidx0010_specs_0048_0056
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T20:15:18.247496+00:00
-- url     : https://prove2.me/theorems/0eb135f2-8f2d-43e9-830e-3e2920a0231d
-- title:
--   Freiman.section14_s0015_coverage0005_parentidx0010_specs_0048_0056
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 15).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 48).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 15 10 gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_coverage0005_parentidx0010_specs_0048_0056 : ∀ gs ∈ (((section14State section14Catalog 15).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 48).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 15 10 gs.1 j := by sorry
