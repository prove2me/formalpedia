-- Prove2me | Theorems.hex_37.hex_c8.Thm_DynApproxIdx_Main_native_good_prepared_new_span_after_old
-- name    : DynApproxIdx.Main.native_good_prepared_new_span_after_old
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:30:54.16906+00:00
-- url     : https://prove2.me/theorems/37c82a99-5748-5533-8683-acf47d98c949
-- title:
--   Fallback-separated new-window words survive the old patch write
-- statement:
--   A good prepared edit places its replacement window beyond the parser's reserved scratch and updated table. Disjoint active windows order the old and new source bands; the old publication record places its output after its source. Combining these facts with the execution frame preserves the complete new-window span through old-side publication.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_c2.hex_78.Def_DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOld
import Theorems.hex_46.hex_9c.Thm_DynApproxIdx_Main_native_good_prepared_new_source_floor_shifted
import Theorems.hex_d2.hex_22.Thm_DynApproxIdx_Main_native_published_window_separation
import Theorems.hex_7c.hex_9d.Thm_DynApproxIdx_Main_native_prepared_new_window_separated_span

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedNewSpanAfterOld

theorem native_good_prepared_new_span_after_old : NativeGoodPreparedNewSpanAfterOld.Spec := by sorry
end DynApproxIdx.Main
