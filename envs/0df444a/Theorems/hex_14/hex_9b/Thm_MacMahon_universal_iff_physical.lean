-- Prove2me | Theorems.hex_14.hex_9b.Thm_MacMahon_universal_iff_physical
-- name    : MacMahon.universal_iff_physical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:33:18.294249+00:00
-- url     : https://prove2.me/theorems/149bc770-00fd-4b9e-a654-6a7d10c3ad6a
-- title:
--   Mac Mahon: universal iff physical
-- statement:
--   The Mac Mahon construction uses the universal iff physical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Geometry.lean#L181-L184
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Geometry.lean#L181-L184

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon

theorem MacMahon.universal_iff_physical (a : Inventory) : Universal a ↔ PhysicalUniversal a := by sorry
