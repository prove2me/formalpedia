-- Prove2me | Theorems.hex_07.hex_2c.Thm_DynApproxIdx_Main_native_good_prepared_canonical_window_words
-- name    : DynApproxIdx.Main.native_good_prepared_canonical_window_words
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T10:46:39.419718+00:00
-- url     : https://prove2.me/theorems/072c3f17-25df-5ebd-afb5-f554e1cda86e
-- title:
--   Ingress canonical names realize prepared parser source arrays
-- statement:
--   The letter ingress vocabulary is duplicate-free and records the edited letter at its assigned identifier. Naming each parse symbol by its position in that vocabulary makes the prepared old and new RAM windows exactly the corresponding numeric parser source arrays.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, deriving a canonical identifier interpretation for prepared edit windows.

import Definitions.hex_44.hex_3b.Def_DynApproxIdx_Main_NativeGoodPreparedCanonicalWindowWords

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedCanonicalWindowWords DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.LocalParseSplice

theorem native_good_prepared_canonical_window_words : NativeGoodPreparedCanonicalWindowWords.Spec := by sorry
end DynApproxIdx.Main
