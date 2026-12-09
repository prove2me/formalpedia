-- Prove2me | Theorems.hex_40.hex_10.Thm_DynApproxIdx_Main_measured_recompression_edit
-- name    : DynApproxIdx.Main.measured_recompression_edit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:22:47.688202+00:00
-- url     : https://prove2.me/theorems/40105e62-4cb3-56c3-85d2-f43aae90c8be
-- title:
--   Update the complete recompression sequence through explicit short parent patches
-- statement:
--   A concrete procedure updates the complete balanced sequence of every parse level after any contiguous replacement. It preserves the passes and constructs the true edited parse, including the precise final parent patch. At level i either emitted replacement list has length at most its initial length plus 2i. External equal-symbol runs remain encoded as one symbol and multiplicity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, propagation of a text insertion or deletion through the shared signature parse.

import Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice

namespace DynApproxIdx.Main
open DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.MeasuredParseEndpoints DynApproxIdx.Main.MeasuredSequence

theorem measured_recompression_edit (layers : List Layer) (x y : Tokens) (p : Patch)
    (old : represents layers x) (changeText : applies p x y) :
    let out := update layers p
    let passes := layers.map Prod.fst
    (out.1.map Prod.fst=passes) ∧ represents out.1 y ∧
    applies out.2 (IndexedFragmentKeys.topLayer x passes) (IndexedFragmentKeys.topLayer y passes) ∧
    (deltas layers p).length=layers.length+1 ∧
    ∀ i (hi : i < (deltas layers p).length),
      (deltas layers p)[i].1 ≤ p.old.length+2*i ∧ (deltas layers p)[i].2 ≤ p.new.length+2*i := by sorry
end DynApproxIdx.Main
