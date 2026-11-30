-- Prove2me | Theorems.hex_07.hex_fc.Thm_Freiman_section14_s0011_plan0006_specs_0032_0048
-- name    : Freiman.section14_s0011_plan0006_specs_0032_0048
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T12:11:14.261122+00:00
-- url     : https://prove2.me/theorems/07fc03dd-64ec-4824-b16d-08e20494376f
-- title:
--   Freiman.section14_s0011_plan0006_specs_0032_0048
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 11).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_plan0006_specs_0032_0048 : ∀ gs ∈ (((section14State section14Catalog 11).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
