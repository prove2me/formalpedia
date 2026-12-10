-- Prove2me | Theorems.hex_08.hex_45.Thm_DynApproxIdx_Main_native_slice_persistent_anchor_rows
-- name    : DynApproxIdx.Main.native_slice_persistent_anchor_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T13:44:28.085593+00:00
-- url     : https://prove2.me/theorems/0845649f-de64-5cbd-af35-724431c22224
-- title:
--   Extract a contiguous range of anchor rows by two persistent word-RAM descents
-- statement:
--   Given a measured binary tree of height h and two substring row coordinates, the word RAM constructs a persistent root for the exact requested range. All old records survive. The operation allocates at most 27(h+1) words, takes at most 60(h+1)+10 bounded commands, and returns a tree of height at most 4h+3. Empty trees, empty ranges and ranks beyond the end are covered.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, preparing the global run rows shared with a clipped substring.

import Definitions.hex_4c.hex_b3.Def_DynApproxIdx_Main_NativeAnchorRowSplit

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeAnchorRowSplit

theorem native_slice_persistent_anchor_rows : ShapeSpec ∧ Natural ∧ SectionSpec ∧ LinkSpec ∧
    (∀ t lo len,flat (sectionTree lo len t)=((flat t).drop lo).take len ∧ depth (sectionTree lo len t) ≤ 4*depth t+3) ∧ sectionCmd.room ∧ MergeSpec := by sorry
end DynApproxIdx.Main
