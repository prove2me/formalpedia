-- Prove2me | Theorems.hex_11.hex_fb.Thm_Freiman_section14_s0010_plan0004_specs_0032_0048
-- name    : Freiman.section14_s0010_plan0004_specs_0032_0048
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T16:00:58.802978+00:00
-- url     : https://prove2.me/theorems/11fbf79a-12bc-482c-866d-585626298684
-- title:
--   Freiman.section14_s0010_plan0004_specs_0032_0048
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 10).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 16, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_plan0004_specs_0032_0048 : ∀ gs ∈ (((section14State section14Catalog 10).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 16, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
