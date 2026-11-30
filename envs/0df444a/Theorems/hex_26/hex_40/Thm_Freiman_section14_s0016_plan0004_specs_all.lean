-- Prove2me | Theorems.hex_26.hex_40.Thm_Freiman_section14_s0016_plan0004_specs_all
-- name    : Freiman.section14_s0016_plan0004_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T00:56:09.908987+00:00
-- url     : https://prove2.me/theorems/2640487d-78e0-4b28-aeeb-62e7f3a10ffe
-- title:
--   Freiman.section14_s0016_plan0004_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 16).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_plan0004_specs_all : ∀ gs ∈ ((section14State section14Catalog 16).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
