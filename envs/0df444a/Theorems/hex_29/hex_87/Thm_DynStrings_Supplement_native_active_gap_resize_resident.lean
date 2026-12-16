-- Prove2me | Theorems.hex_29.hex_87.Thm_DynStrings_Supplement_native_active_gap_resize_resident
-- name    : DynStrings.Supplement.native_active_gap_resize_resident
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-16T16:16:21.506484+00:00
-- url     : https://prove2.me/theorems/298760a0-b507-5175-bd1e-f0e05c0a258c
-- title:
--   Resident charge of an active packed-gap page resize
-- statement:
--   Consider an active packed-gap page resize with four distinct owned blocks: the descriptor, the original normal page, the reserved page, and the copy record. The descriptor and record each have four words, and the two page sizes sum to at most twenty times one plus the frozen occupancy. The cursor copies two cells per visit until the frozen prefix is complete. Assume it is still pending and the frozen occupancy is at most the current occupancy plus the number of visits. Then the four blocks, including their allocation records, use at most 52 resident words per live slot.
-- source:
--   A supporting Word-RAM resident-space bound for the packed order dictionaries in Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Theorem 6.1.

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open DynStrings.Supplement
open scoped BigOperators

theorem DynStrings.Supplement.native_active_gap_resize_resident {w : ℕ} (m : Mem w)
    {record descriptor active reserve live frozen copied visits : ℕ}
    {R D P Q : Block w}
    (recordOutside : record ∉ ({descriptor, active, reserve} : Finset ℕ))
    (descriptorOutside : descriptor ∉ ({active, reserve} : Finset ℕ))
    (activeOutside : active ≠ reserve)
    (recordAt : m.heap record = some R) (descriptorAt : m.heap descriptor = some D)
    (activeAt : m.heap active = some P) (reserveAt : m.heap reserve = some Q)
    (recordOwned : R.callerOwned = false) (descriptorOwned : D.callerOwned = false)
    (activeOwned : P.callerOwned = false) (reserveOwned : Q.callerOwned = false)
    (recordSize : R.size = 4) (descriptorSize : D.size = 4)
    (pageSize : P.size + Q.size ≤ 20 * (frozen + 1))
    (calendar : copied = min frozen (2 * visits))
    (pending : copied < frozen) (occupancy : frozen ≤ live + visits) :
    (∑ a ∈ ({record, descriptor, active, reserve} : Finset ℕ),
      match m.heap a with
      | none => 0
      | some B => if B.callerOwned then 0 else B.size + 1) ≤ 52 * live := by
  sorry
