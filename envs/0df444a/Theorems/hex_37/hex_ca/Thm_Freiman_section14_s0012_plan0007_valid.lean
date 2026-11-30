-- Prove2me | Theorems.hex_37.hex_ca.Thm_Freiman_section14_s0012_plan0007_valid
-- name    : Freiman.section14_s0012_plan0007_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T05:54:52.722308+00:00
-- url     : https://prove2.me/theorems/37ca68be-16a6-4736-999d-f84c6c4d5670
-- title:
--   Freiman.section14_s0012_plan0007_valid
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ p ∈ ((section14State section14Catalog 12).plans.drop 7).take 1, section14PlanValid section14Catalog (section14State section14Catalog 12) p
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_plan0007_valid : ∀ p ∈ ((section14State section14Catalog 12).plans.drop 7).take 1, section14PlanValid section14Catalog (section14State section14Catalog 12) p := by sorry
