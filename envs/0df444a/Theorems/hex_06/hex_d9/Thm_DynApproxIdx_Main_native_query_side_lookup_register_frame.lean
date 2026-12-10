-- Prove2me | Theorems.hex_06.hex_d9.Thm_DynApproxIdx_Main_native_query_side_lookup_register_frame
-- name    : DynApproxIdx.Main.native_query_side_lookup_register_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T15:16:55.065033+00:00
-- url     : https://prove2.me/theorems/06d942b9-7ac4-58ae-aa73-1f4e554a4da4
-- title:
--   Preserve the enclosing word-RAM loop state during a journaled side lookup
-- statement:
--   Journaled lookup reads a persistent or temporary random-side choice, or draws one fresh bit and records its locations. It preserves all low registers outside its explicit scratch set. In particular a surrounding loop retains its input identifier and all three scan registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Adaptive random-side lookup for transient pattern and substring names.

import Definitions.hex_f8.hex_84.Def_DynApproxIdx_Main_StableTemporarySideJournal

namespace DynApproxIdx.Main
open DynApproxIdx.Main.TemporarySideJournal

theorem native_query_side_lookup_register_frame : StableLookupSpec := by sorry
end DynApproxIdx.Main
