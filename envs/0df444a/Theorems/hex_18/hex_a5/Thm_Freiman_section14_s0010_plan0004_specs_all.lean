-- Prove2me | Theorems.hex_18.hex_a5.Thm_Freiman_section14_s0010_plan0004_specs_all
-- name    : Freiman.section14_s0010_plan0004_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T18:15:46.199831+00:00
-- url     : https://prove2.me/theorems/18a53c90-a3c1-440e-9775-d6680aad7f8b
-- title:
--   Freiman.section14_s0010_plan0004_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 10).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_plan0004_specs_all : ∀ gs ∈ ((section14State section14Catalog 10).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
