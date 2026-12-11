-- Prove2me | Theorems.hex_1f.hex_17.Thm_DynApproxIdx_Main_native_raw_base_splice_meaning
-- name    : DynApproxIdx.Main.native_raw_base_splice_meaning
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:52:37.567236+00:00
-- url     : https://prove2.me/theorems/1f17a7e9-68d1-5cbd-b827-43a8b446a6f1
-- title:
--   Identify the raw text represented by the native base splice
-- statement:
--   The persistent raw base tree still spells the exact edited text after inserting an interned letter or deleting the selected ordinal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6b.hex_15.Def_DynApproxIdx_Main_NativeRawBaseEditMeaning

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRawBaseEditMeaning

theorem native_raw_base_splice_meaning : NativeRawBaseEditMeaning.Spec := by sorry
end DynApproxIdx.Main
