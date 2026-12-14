-- Prove2me | Theorems.hex_1c.hex_5d.Thm_DynApproxIdx_Main_native_first_raw_edit
-- name    : DynApproxIdx.Main.native_first_raw_edit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:35:34.729645+00:00
-- url     : https://prove2.me/theorems/1c5d68c1-4842-5baa-a435-0880f3dc558d
-- title:
--   Initializing the raw edit arena from the fixed-scale header
-- statement:
--   A fixed RAM command reads the scale $s$ and installs the empty raw dictionary, allocation cursor, radix and fallback buffers on the first edit. If the root is already positive the command leaves memory unchanged. Under the fallback capacity bounds the command costs thirteen natural evaluation steps for initialization and one on the positive-root path. It preserves all memory outside the configuration fields.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_88.hex_73.Def_DynApproxIdx_Main_NativeFirstRawEdit

namespace DynApproxIdx.Main

theorem native_first_raw_edit : NativeFirstRawEdit.Spec := by sorry

end DynApproxIdx.Main
