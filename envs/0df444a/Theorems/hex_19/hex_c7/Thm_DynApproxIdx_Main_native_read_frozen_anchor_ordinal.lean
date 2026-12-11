-- Prove2me | Theorems.hex_19.hex_c7.Thm_DynApproxIdx_Main_native_read_frozen_anchor_ordinal
-- name    : DynApproxIdx.Main.native_read_frozen_anchor_ordinal
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T01:33:36.123252+00:00
-- url     : https://prove2.me/theorems/19c742b6-c0b2-5d7f-9465-3e189e927728
-- title:
--   Read an exact frozen anchor by immutable ordinal
-- statement:
--   The native measured traversal returns the current coordinate and liveness of a specified slot while preserving the original frozen image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_15.hex_09.Def_DynApproxIdx_Main_NativeReadFrozenOrdinal

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeReadFrozenOrdinal

theorem native_read_frozen_anchor_ordinal : NativeReadFrozenOrdinal.Spec := by sorry
end DynApproxIdx.Main
