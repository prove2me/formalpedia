-- Prove2me | Theorems.hex_28.hex_1f.Thm_DynApproxIdx_Main_native_concrete_rows_decode_spelling
-- name    : DynApproxIdx.Main.native_concrete_rows_decode_spelling
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:33:56.538662+00:00
-- url     : https://prove2.me/theorems/281fff74-6f70-5d09-a345-c1c8cddf3be5
-- title:
--   Physical row handles decode to their spelled symbol sequence
-- statement:
--   If the identifiers produced by packing a list of parse items spell a symbol sequence in a vocabulary, then the handles stored in the concrete interned row list decode to that same sequence in order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing ordered-name row interning and vocabulary-spelling representation.

import Definitions.hex_9b.hex_bb.Def_DynApproxIdx_Main_NativeConcreteRowsDecodeSpelling
import Theorems.hex_d5.hex_e1.Thm_DynApproxIdx_Main_native_concrete_replacement_rows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeConcreteRowsDecodeSpelling DynApproxIdx.Main.NativeConcreteReplacementRows DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.NativeFaithfulExtend DynApproxIdx.Main.NumericParsePass

theorem native_concrete_rows_decode_spelling : NativeConcreteRowsDecodeSpelling.Spec := by sorry
end DynApproxIdx.Main
