-- Prove2me | Theorems.hex_41.hex_15.Thm_DynStrings_Supplement_fusion_edit_path_replace
-- name    : DynStrings.Supplement.fusion_edit_path_replace
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T13:16:58.340742+00:00
-- url     : https://prove2.me/theorems/41152231-eb88-5b63-9f67-4fdb26207306
-- title:
--   Replace a fusion-tree leaf along a disjoint edit path
-- statement:
--   A replacement leaf with the same descriptor and upper fence can be installed through a disjoint edit path. The remaining heap cells are unchanged. The new tree has the same height, its unaffected child certificates are preserved, and the logical replacement applies exactly to the selected key.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_63.hex_75.Def_DynStrings_Supplement_FusionEditPath

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_edit_path_replace {w : ℕ} {m n : Mem w} {b x : ℕ} {writes : Finset ℕ}
    {target bound entry height upper : ℕ} {leafRows rows newLeaf : List (ℕ × Val w)}
    (path : FusionEditPath m b x writes target bound leafRows entry height upper rows)
    (frame : FusionHeapFrame writes m n)
    (replacement : Val w → Prop)
    (updated : FusionTreeRep n b target 0 bound newLeaf)
    (hNonempty : 0 < height → 0 < newLeaf.length)
    (hEdit : ∀ item, item ∈ newLeaf ↔ if item.1 = x then replacement item.2 else item ∈ leafRows) :
    ∃ newRows, FusionTreeRep n b entry height upper newRows ∧
      (0 < newLeaf.length → 0 < newRows.length) ∧
      ∀ item, item ∈ newRows ↔ if item.1 = x then replacement item.2 else item ∈ rows := by
  sorry
