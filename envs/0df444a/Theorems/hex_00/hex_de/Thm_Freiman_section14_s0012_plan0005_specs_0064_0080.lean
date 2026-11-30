-- Prove2me | Theorems.hex_00.hex_de.Thm_Freiman_section14_s0012_plan0005_specs_0064_0080
-- name    : Freiman.section14_s0012_plan0005_specs_0064_0080
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T03:57:33.41135+00:00
-- url     : https://prove2.me/theorems/00de84ae-b879-42ce-b8ea-2f8625e03b2d
-- title:
--   Freiman.section14_s0012_plan0005_specs_0064_0080
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 12).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 16, section14SpecValid section14Catalog (section14State section14Catalog 12) ((section14State section14Catalog 12).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_plan0005_specs_0064_0080 : ∀ gs ∈ (((section14State section14Catalog 12).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 16, section14SpecValid section14Catalog (section14State section14Catalog 12) ((section14State section14Catalog 12).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
