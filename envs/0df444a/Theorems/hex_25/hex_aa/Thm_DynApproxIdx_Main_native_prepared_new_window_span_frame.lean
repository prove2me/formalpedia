-- Prove2me | Theorems.hex_25.hex_aa.Thm_DynApproxIdx_Main_native_prepared_new_window_span_frame
-- name    : DynApproxIdx.Main.native_prepared_new_window_span_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:01:48.851799+00:00
-- url     : https://prove2.me/theorems/25aa7e21-eb45-5eb6-9d99-42bab7be4b4b
-- title:
--   Old-side publication preserves a separated prepared new-window span
-- statement:
--   The old patch execution leaves the new window's pointer cells and source-word cells unchanged whenever those addresses lie outside the old table allocation and old source buffer, and outside the loader and commit control cells. Thus the prepared new-window span remains valid after publishing the old side.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_a4.hex_4b.Def_DynApproxIdx_Main_NativePreparedNewWindowSpanFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePreparedNewWindowSpanFrame

theorem native_prepared_new_window_span_frame : NativePreparedNewWindowSpanFrame.Spec := by sorry
end DynApproxIdx.Main
