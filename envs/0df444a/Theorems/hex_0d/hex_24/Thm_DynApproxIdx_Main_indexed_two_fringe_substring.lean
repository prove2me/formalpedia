-- Prove2me | Theorems.hex_0d.hex_24.Thm_DynApproxIdx_Main_indexed_two_fringe_substring
-- name    : DynApproxIdx.Main.indexed_two_fringe_substring
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:23:38.687498+00:00
-- url     : https://prove2.me/theorems/0d2415e7-3ed0-5fd6-a6d0-a8e1102e4398
-- title:
--   Bounded two-fringe substring views from indexed global parse endpoints
-- statement:
--   All shared recompression passes lift the true substring parse with two bounded explicit buffers and a reference to the global layer. Compressed endpoint descriptors are consumed without expanding an arbitrary-length run.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_1a.hex_dd.Def_DynApproxIdx_Main_SubstringFringeView

namespace DynApproxIdx.Main

open DynApproxIdx.Main.SubstringFringeView DynApproxIdx.Main.IndexedFragmentKeys

theorem indexed_two_fringe_substring (w : List ParseSymbol) (ops : List FragmentPass) (l r : ℕ) (order : l≤r) (bound : r≤w.length) :
    let top:=topLayer w ops
    let part:=topLayer (layerSlice w l r) ops
    let data:=sliceView w ops l r
    let table:=rowView (makeRow .runs top) data.1
    data.1.tokens top=part ∧ data.1.first≤data.1.stop ∧ data.1.stop≤top.length ∧
    data.1.fringe≤2*ops.length ∧ data.2≤ops.length*(ops.length+3) ∧
    table.rows (parseRuns top)=parseRuns part ∧ table.first≤table.stop ∧
    table.stop≤(parseRuns top).length ∧ table.left.length+table.right.length≤2*(ops.length+1) := by sorry

end DynApproxIdx.Main
