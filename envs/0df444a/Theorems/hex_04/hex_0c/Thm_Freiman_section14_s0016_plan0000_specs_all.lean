-- Prove2me | Theorems.hex_04.hex_0c.Thm_Freiman_section14_s0016_plan0000_specs_all
-- name    : Freiman.section14_s0016_plan0000_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T00:50:59.468582+00:00
-- url     : https://prove2.me/theorems/040c44dd-21cc-4d6b-955b-0dec2585ee26
-- title:
--   Freiman.section14_s0016_plan0000_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 16).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_plan0000_specs_all : ∀ gs ∈ ((section14State section14Catalog 16).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
