-- Prove2me | Theorems.hex_31.hex_de.Thm_DynApproxIdx_Main_native_faithful_splice
-- name    : DynApproxIdx.Main.native_faithful_splice
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:13:47.376743+00:00
-- url     : https://prove2.me/theorems/31de5574-9313-5a84-b1ed-0d456f187a41
-- title:
--   Splicing faithful entries into a faithful dictionary keeps its parse contexts faithful
-- statement:
--   If a sound dictionary and a sound replacement both consist of faithful entries, then every splice of the replacement into the dictionary has faithful parse contexts.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_a2.hex_80.Def_DynApproxIdx_Main_NativeFaithfulSplice

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulSplice

theorem native_faithful_splice : NativeFaithfulSplice.Spec := by sorry
end DynApproxIdx.Main
