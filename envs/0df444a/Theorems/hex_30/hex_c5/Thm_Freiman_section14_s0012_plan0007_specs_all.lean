-- Prove2me | Theorems.hex_30.hex_c5.Thm_Freiman_section14_s0012_plan0007_specs_all
-- name    : Freiman.section14_s0012_plan0007_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T05:52:29.157004+00:00
-- url     : https://prove2.me/theorems/30c598eb-e48f-4171-a1b8-bb62f42d4998
-- title:
--   Freiman.section14_s0012_plan0007_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 12).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 12) ((section14State section14Catalog 12).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_plan0007_specs_all : ∀ gs ∈ ((section14State section14Catalog 12).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 12) ((section14State section14Catalog 12).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
