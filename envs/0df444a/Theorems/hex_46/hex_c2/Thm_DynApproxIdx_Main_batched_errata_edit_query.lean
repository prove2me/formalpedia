-- Prove2me | Theorems.hex_46.hex_c2.Thm_DynApproxIdx_Main_batched_errata_edit_query
-- name    : DynApproxIdx.Main.batched_errata_edit_query
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:06:53.067307+00:00
-- url     : https://prove2.me/theorems/46c2003e-14eb-51a3-966c-7f19f11b39d4
-- title:
--   A grouped dictionary query preserves all prefix-edit multiplicities
-- statement:
--   An actual query routes whole dictionaries using the weighted hierarchy, first by depth of divergence from a reference word and then by next symbol. For every identifier the sum returned by the resulting whole-group requests equals its full prefix-edit search multiplicity. Groups are either reported directly, searched with one fewer edit, or searched at the original budget after a shared off-path symbol is consumed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, and the static k-errata construction of Cole, Gottlieb and Lewenstein (STOC 2004, Section 3).

import Definitions.hex_e3.hex_ff.Def_DynApproxIdx_Main_BatchedErrataSearch

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.GreedyPrefix DynApproxIdx.Main.BatchedErrata

theorem batched_errata_edit_query (r p : Word) (db : List Entry) (k id : ℕ) :
    ((batch r p db).map (result k id)).sum=tally (reports (k+1) p) id db := by sorry
end DynApproxIdx.Main
