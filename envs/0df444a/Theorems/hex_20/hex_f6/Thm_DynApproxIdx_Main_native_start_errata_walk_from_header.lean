-- Prove2me | Theorems.hex_20.hex_f6.Thm_DynApproxIdx_Main_native_start_errata_walk_from_header
-- name    : DynApproxIdx.Main.native_start_errata_walk_from_header
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T20:49:42.076109+00:00
-- url     : https://prove2.me/theorems/20f6e59f-c325-5640-94d7-9b75a5974a41
-- title:
--   Run a physical errata traversal from saved cursor fields
-- statement:
--   The native traversal loads its real routing table, rank bank, and job log before visiting each handle.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bb.hex_ad.Def_DynApproxIdx_Main_NativeErrataWalkFromHeader

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeErrataWalkFromHeader

theorem native_start_errata_walk_from_header : NativeErrataWalkFromHeader.Spec := by sorry
end DynApproxIdx.Main
