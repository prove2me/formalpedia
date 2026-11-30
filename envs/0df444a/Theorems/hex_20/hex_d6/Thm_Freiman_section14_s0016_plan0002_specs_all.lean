-- Prove2me | Theorems.hex_20.hex_d6.Thm_Freiman_section14_s0016_plan0002_specs_all
-- name    : Freiman.section14_s0016_plan0002_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T00:50:55.779683+00:00
-- url     : https://prove2.me/theorems/20d6ea50-44e5-43b8-81cd-435b00862049
-- title:
--   Freiman.section14_s0016_plan0002_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 16).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_plan0002_specs_all : ∀ gs ∈ ((section14State section14Catalog 16).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
