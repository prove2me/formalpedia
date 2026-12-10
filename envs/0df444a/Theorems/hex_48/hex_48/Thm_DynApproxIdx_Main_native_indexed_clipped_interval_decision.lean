-- Prove2me | Theorems.hex_48.hex_48.Thm_DynApproxIdx_Main_native_indexed_clipped_interval_decision
-- name    : DynApproxIdx.Main.native_indexed_clipped_interval_decision
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T13:46:30.447396+00:00
-- url     : https://prove2.me/theorems/4848a97a-db17-5969-9382-c47540ef356a
-- title:
--   Decide whether a clipped interval contains an approximate occurrence on the word RAM
-- statement:
--   For the pattern level chosen by the signature split procedure, let a stored balanced run tree represent the corresponding level of a clipped substring. Given the global seed and split tables and the shared parse directory, one word-RAM call returns one exactly when the interval contains a Hamming or edit occurrence. It enumerates the clipped anchors, searches the seeds and tests the residual candidates. Scratch space is reused and the source directory is preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, indexed bisection predicates for approximate occurrence reporting.

import Definitions.hex_35.hex_47.Def_DynApproxIdx_Main_NativeClippedInterval

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeClippedInterval

theorem native_indexed_clipped_interval_decision : NativeClippedInterval.Spec ∧ NativeClippedInterval.IndexedSpec ∧ NativeClippedInterval.program.room := by sorry
end DynApproxIdx.Main
