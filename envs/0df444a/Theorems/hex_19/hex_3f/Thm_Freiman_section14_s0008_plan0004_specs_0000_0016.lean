-- Prove2me | Theorems.hex_19.hex_3f.Thm_Freiman_section14_s0008_plan0004_specs_0000_0016
-- name    : Freiman.section14_s0008_plan0004_specs_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T06:19:44.369035+00:00
-- url     : https://prove2.me/theorems/193fdd8b-53be-4fc1-b4c0-ec459edf3b6c
-- title:
--   Freiman.section14_s0008_plan0004_specs_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 8) ((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_plan0004_specs_0000_0016 : ∀ gs ∈ (((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 8) ((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
