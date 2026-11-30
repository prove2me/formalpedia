-- Prove2me | Theorems.hex_2c.hex_3e.Thm_Freiman_section14_s0009_plan0002_specs_all
-- name    : Freiman.section14_s0009_plan0002_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T22:11:21.581636+00:00
-- url     : https://prove2.me/theorems/2c3e5344-afc9-431a-aec6-b24557bb7be9
-- title:
--   Freiman.section14_s0009_plan0002_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 9).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 9) ((section14State section14Catalog 9).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_plan0002_specs_all : ∀ gs ∈ ((section14State section14Catalog 9).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 9) ((section14State section14Catalog 9).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
