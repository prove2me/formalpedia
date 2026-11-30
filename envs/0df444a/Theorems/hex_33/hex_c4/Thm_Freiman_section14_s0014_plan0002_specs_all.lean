-- Prove2me | Theorems.hex_33.hex_c4.Thm_Freiman_section14_s0014_plan0002_specs_all
-- name    : Freiman.section14_s0014_plan0002_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T03:02:10.106095+00:00
-- url     : https://prove2.me/theorems/33c4b891-dd4c-4078-bd3a-3a574629cd92
-- title:
--   Freiman.section14_s0014_plan0002_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 14).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 14) ((section14State section14Catalog 14).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_plan0002_specs_all : ∀ gs ∈ ((section14State section14Catalog 14).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 14) ((section14State section14Catalog 14).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
