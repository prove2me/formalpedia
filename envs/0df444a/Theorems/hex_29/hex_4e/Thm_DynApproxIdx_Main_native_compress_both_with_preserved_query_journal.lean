-- Prove2me | Theorems.hex_29.hex_4e.Thm_DynApproxIdx_Main_native_compress_both_with_preserved_query_journal
-- name    : DynApproxIdx.Main.native_compress_both_with_preserved_query_journal
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:58:10.206696+00:00
-- url     : https://prove2.me/theorems/294ea346-9180-5fc5-b422-55033457652c
-- title:
--   Compress both fringes while retaining the temporary query journal cursor
-- statement:
--   A bounded word-RAM command runs both serialized compression jobs and preserves the query journal cursor. The exact two output buffers, extended vocabulary, and space reservation agree with the sequential fringe contract.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Joint compact substring recompression on the random word RAM.

import Definitions.hex_cb.hex_72.Def_DynApproxIdx_Main_NativeExecuteJournaledPair

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecuteJournaledPair

theorem native_compress_both_with_preserved_query_journal : NativeExecuteJournaledPair.Spec := by sorry
end DynApproxIdx.Main
