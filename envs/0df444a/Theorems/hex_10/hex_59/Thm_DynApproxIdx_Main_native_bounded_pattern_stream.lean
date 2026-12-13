-- Prove2me | Theorems.hex_10.hex_59.Thm_DynApproxIdx_Main_native_bounded_pattern_stream
-- name    : DynApproxIdx.Main.native_bounded_pattern_stream
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T15:47:49.99009+00:00
-- url     : https://prove2.me/theorems/10592ae2-5cf1-55d5-8164-fb62b7f66a49
-- title:
--   Oversized query patterns do not require a heap-sized buffer
-- statement:
--   The original pattern length is required to fit in one RAM word, but the heap-buffer range is required only when the pattern length is at most the cutoff. Patterns longer than the cutoff are drained from the input tape without heap storage; patterns at or below the cutoff are copied into the bounded slice. Both branches consume exactly the pattern and preserve unrelated memory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_fe.hex_52.Def_DynApproxIdx_Main_NativeBoundedPatternStream

namespace DynApproxIdx.Main
theorem native_bounded_pattern_stream : NativeBoundedPatternStream.Spec := by sorry
end DynApproxIdx.Main
