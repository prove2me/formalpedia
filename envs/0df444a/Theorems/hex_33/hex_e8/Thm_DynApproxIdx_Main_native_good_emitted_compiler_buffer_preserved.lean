-- Prove2me | Theorems.hex_33.hex_e8.Thm_DynApproxIdx_Main_native_good_emitted_compiler_buffer_preserved
-- name    : DynApproxIdx.Main.native_good_emitted_compiler_buffer_preserved
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T01:45:24.093718+00:00
-- url     : https://prove2.me/theorems/33e82799-f864-5973-af79-5620ffaaae58
-- title:
--   Emitted compiler rows survive parse repair
-- statement:
--   Rows emitted by an edit for the next parse level retain their serialized compiler representation across the current level’s directory repair, provided the buffer is placed above the separated scratch region. This is the cross-level buffer invariant needed before constructing the next compiler input.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; physical compiler buffer frame and emitted row serialization

import Definitions.hex_5a.hex_e4.Def_DynApproxIdx_Main_NativeGoodEmittedCompilerBufferPreserved

import Definitions.hex_5a.hex_e4.Def_DynApproxIdx_Main_NativeGoodEmittedCompilerBufferPreserved
namespace DynApproxIdx.Main
theorem native_good_emitted_compiler_buffer_preserved : NativeGoodEmittedCompilerBufferPreserved.Spec := by
  sorry
end DynApproxIdx.Main
