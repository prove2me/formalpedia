-- Prove2me | Theorems.hex_40.hex_f3.Thm_DynStrings_Supplement_fusion_delete_heap_node
-- name    : DynStrings.Supplement.fusion_delete_heap_node
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T08:18:06.844496+00:00
-- url     : https://prove2.me/theorems/40f33577-a6fa-54e9-bb3a-0ae4e599ff78
-- title:
--   Delete an existing key from a heap fusion node in 589 Word-RAM instructions
-- statement:
--   A 589-instruction Word-RAM routine deletes a present key from a heap fusion node. It updates the packed rows and available slots, drops any newly unused significant column, and also covers deletion of the last key. It preserves space, the allocation and coin cursors, all blocks except the node header, and the exact significant-column invariant.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_cb.hex_23.Def_DynStrings_Supplement_FusionHeapDelete

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_delete_heap_node {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr x r s posWidth cap mask width k : ℕ)
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hnode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hSelectors : ProjectionSelectorHeader head L.flagsWidth width (k ^ 2 / 2))
    (hsep : keyAddr ≠ addr) (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hx : x < 2 ^ w) (hPresent : x ∈ keys) (hsort : keys.Pairwise (· < ·))
    (hcover : Covers keys.toFinset L.positions) (hWidth : L.positions.length < r) (hrw : r ≤ w)
    (hRowFit : r * keys.length ≤ w) (hSlotFit : s * slots.length ≤ w) (hsw : 0 < s)
    (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) (hPosWidth : 0 < posWidth)
    (hPosFit : posWidth * L.positions.length ≤ w) (hPosDigits : ∀ q ∈ L.positions, q < 2 ^ posWidth) :
    let out := run junk deleteHeapFusionNode ω ⟨0, m, .running⟩ 589
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      ∃ (i : ℕ) (hi : i < keys.length), keys[i] = x ∧ ∃ R next B,
        let rows := keys.eraseIdx i
        R.Valid w ∧ R.Complete ∧ Covers rows.toFinset R.positions ∧
        (ExactColumnMask L keys.toFinset → ExactColumnMask R rows.toFinset) ∧
        rows.Pairwise (· < ·) ∧ rows.toFinset = keys.toFinset.erase x ∧
        InsertionHeapNode out.mem addr keyAddr R rows (slots.eraseIdx i) r s posWidth cap next B ∧
        ProjectionSelectorHeader B R.flagsWidth width (k ^ 2 / 2) := by
  sorry
