-- Prove2me | Theorems.hex_41.hex_88.Thm_Freiman_section14_s0009_plan0004_specs_0064_0070
-- name    : Freiman.section14_s0009_plan0004_specs_0064_0070
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T19:07:46.710608+00:00
-- url     : https://prove2.me/theorems/4188557e-3da4-4b8b-a8fc-85cec0bdc533
-- title:
--   Freiman.section14_s0009_plan0004_specs_0064_0070
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 9).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 6, section14SpecValid section14Catalog (section14State section14Catalog 9) ((section14State section14Catalog 9).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_plan0004_specs_0064_0070 : ∀ gs ∈ (((section14State section14Catalog 9).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 6, section14SpecValid section14Catalog (section14State section14Catalog 9) ((section14State section14Catalog 9).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
