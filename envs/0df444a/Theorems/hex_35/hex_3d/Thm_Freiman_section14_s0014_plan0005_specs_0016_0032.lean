-- Prove2me | Theorems.hex_35.hex_3d.Thm_Freiman_section14_s0014_plan0005_specs_0016_0032
-- name    : Freiman.section14_s0014_plan0005_specs_0016_0032
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T00:29:17.818794+00:00
-- url     : https://prove2.me/theorems/353d4b07-2f3d-45bb-8cc7-8bdd577598a2
-- title:
--   Freiman.section14_s0014_plan0005_specs_0016_0032
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 14).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 16, section14SpecValid section14Catalog (section14State section14Catalog 14) ((section14State section14Catalog 14).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_plan0005_specs_0016_0032 : ∀ gs ∈ (((section14State section14Catalog 14).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 16, section14SpecValid section14Catalog (section14State section14Catalog 14) ((section14State section14Catalog 14).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
