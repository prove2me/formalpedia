-- Prove2me | Theorems.hex_41.hex_f5.Thm_DynStrings_Supplement_fusion_insert_heap_existing_column
-- name    : DynStrings.Supplement.fusion_insert_heap_existing_column
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T04:22:16.343863+00:00
-- url     : https://prove2.me/theorems/41f5ee13-6a93-5629-b0a8-2975092b5bcd
-- title:
--   Insert into a heap fusion node at an existing column in 605 Word-RAM instructions
-- statement:
--   A 605-instruction Word-RAM routine inserts a new key in a nonempty fusion node when its discrepancy bit is already significant and the node has room. It requires the node pointer and new key in registers, loads all other data from memory, and leaves the updated ordinary node plus its exact auxiliary header and free-slot mask.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_aa.hex_48.Def_DynStrings_Supplement_FusionHeapInsertExisting

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_insert_heap_existing_column {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr x r s posWidth cap mask : ℕ)
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hnode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hsep : keyAddr ≠ addr) (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hx : x < 2 ^ w) (hfresh : x ∉ keys.toFinset) (hne : keys ≠ []) (hsort : keys.Pairwise (· < ·))
    (hcover : Covers keys.toFinset L.positions)
    (hPresent : ∀ first, Matches keys.toFinset x first → L.mask.testBit (branchBit x first) = true)
    (hrowWidth : L.positions.length < r) (hRowFit : r * (keys.length + 1) ≤ w)
    (hSlotFit : s * (slots.length + 1) ≤ w) (hsw : 0 < s)
    (hPosWidth : 0 < posWidth) (hPosWord : posWidth ≤ w) (hPosFit : posWidth * L.positions.length ≤ w)
    (hPosBound : ∀ p ∈ L.positions, p < 2 ^ (posWidth - 1))
    (hRoom : slots.length < cap) (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) :
    let rank := keyRank keys.toFinset x
    let newKeys := keys.take rank ++ x :: keys.drop rank
    let out := run junk insertHeapExistingColumn ω ⟨0, m, .running⟩ 605
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ newKeys.Pairwise (· < ·) ∧ Covers newKeys.toFinset L.positions ∧
      ∃ slot next B, slot < cap ∧ slot ∉ slots ∧
        InsertionHeapNode out.mem addr keyAddr L newKeys (slots.take rank ++ slot :: slots.drop rank)
          r s posWidth cap next B := by
  sorry
