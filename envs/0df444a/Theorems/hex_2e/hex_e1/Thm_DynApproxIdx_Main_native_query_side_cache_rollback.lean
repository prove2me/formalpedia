-- Prove2me | Theorems.hex_2e.hex_e1.Thm_DynApproxIdx_Main_native_query_side_cache_rollback
-- name    : DynApproxIdx.Main.native_query_side_cache_rollback
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T12:01:21.315382+00:00
-- url     : https://prove2.me/theorems/2ee1f77f-6189-5129-bf21-533b898ee023
-- title:
--   A temporary query reads retained parse sides and erases just its own new cells
-- statement:
--   A temporary query first consults the retained parse-side table, then its private table, and draws a new low bit exactly when both miss. On that miss it appends the two addresses it changes to a journal. The retained table is preserved, and all other data outside the new log and private entries retain their initial values. Lookup takes a constant number of physical instructions. At query exit a word-RAM loop clears all private cells represented in the journal and the journal itself in time linear in the number of entries, including repeated addresses and the empty journal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent randomized partitions for query patterns in the dynamic string collection.

import Definitions.hex_4b.hex_ba.Def_DynApproxIdx_Main_TemporarySideJournal

namespace DynApproxIdx.Main
open DynApproxIdx.Main.TemporarySideJournal

theorem native_query_side_cache_rollback : LookupSpec ∧ CleanupSpec := by sorry
end DynApproxIdx.Main
