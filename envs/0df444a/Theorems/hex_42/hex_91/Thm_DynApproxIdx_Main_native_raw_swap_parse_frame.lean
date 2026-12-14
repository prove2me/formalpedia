-- Prove2me | Theorems.hex_42.hex_91.Thm_DynApproxIdx_Main_native_raw_swap_parse_frame
-- name    : DynApproxIdx.Main.native_raw_swap_parse_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:46:07.42576+00:00
-- url     : https://prove2.me/theorems/4291f4d9-ac48-5b45-a0f4-fe31b8d2a72b
-- title:
--   Preservation of measured parse trees across a raw edit and header exchange
-- statement:
--   The measured parse image is preserved when the published directory rows, allocated source records and companion cells are kept. In particular a pair of reversible header exchanges surrounding a raw edit preserves the indexed fields and parse under the stated separation hypotheses. The temporary backup cells between the directory and first source may change.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_b4.hex_ca.Def_DynApproxIdx_Main_NativeRawSwapParseFrame

namespace DynApproxIdx.Main

theorem native_raw_swap_parse_frame : NativeRawSwapParseFrame.Spec := by sorry

end DynApproxIdx.Main
