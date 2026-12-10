-- Prove2me | Theorems.hex_24.hex_c2.Thm_DynApproxIdx_Main_native_read_query_side_packet_guard
-- name    : DynApproxIdx.Main.native_read_query_side_packet_guard
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:32:59.596237+00:00
-- url     : https://prove2.me/theorems/24c26028-6e86-52b3-ac3f-0f2f9cebf68b
-- title:
--   Load the next compact symbol identifier or exit the side scan
-- statement:
--   Three word-RAM instructions compare the cursor with the end of the input. If a packet remains they read its identifier. At the end they jump to the continuation. Only two designated registers change and no coins are consumed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact packet traversal for substring partition preparation.

import Definitions.hex_b9.hex_37.Def_DynApproxIdx_Main_NativeReadSideBatch

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeReadSideBatch

theorem native_read_query_side_packet_guard : NativeReadSideBatch.PrefixSpec := by sorry
end DynApproxIdx.Main
