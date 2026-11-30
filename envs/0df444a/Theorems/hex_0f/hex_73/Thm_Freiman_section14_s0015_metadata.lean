-- Prove2me | Theorems.hex_0f.hex_73.Thm_Freiman_section14_s0015_metadata
-- name    : Freiman.section14_s0015_metadata
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T17:12:47.278459+00:00
-- url     : https://prove2.me/theorems/0f73c90f-1bfb-4386-80a3-d67248fe886b
-- title:
--   Freiman.section14_s0015_metadata
-- statement:
--   Exact auxiliary assertion from Freiman section 14. certRectangleValid (section14State section14Catalog 15).rectangle ∧ 0 ≤ (section14State section14Catalog 15).rectangle.r0 ∧ 0 ≤ (section14State section14Catalog 15).rectangle.s0 ∧ ((section14Parents section14Catalog (section14State section14Catalog 15)).map (fun p => (section14Bounds section14Catalog p.conditions).toFinset)).toFinset = ((section14ExpectedParents (section14State section14Catalog 15).context).map List.toFinset).toFinset
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_metadata : certRectangleValid (section14State section14Catalog 15).rectangle ∧ 0 ≤ (section14State section14Catalog 15).rectangle.r0 ∧ 0 ≤ (section14State section14Catalog 15).rectangle.s0 ∧ ((section14Parents section14Catalog (section14State section14Catalog 15)).map (fun p => (section14Bounds section14Catalog p.conditions).toFinset)).toFinset = ((section14ExpectedParents (section14State section14Catalog 15).context).map List.toFinset).toFinset := by sorry
