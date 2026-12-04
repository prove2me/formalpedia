-- Prove2me | Theorems.hex_2a.hex_3e.Thm_DynStrings_Supplement_table_queue_wordram
-- name    : DynStrings.Supplement.table_queue_wordram
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T22:55:22.332508+00:00
-- url     : https://prove2.me/theorems/2a3e5169-6107-5b86-a80e-52db4a58522c
-- title:
--   Lemma A.3 auxiliary — Word-RAM entry-queue migration
-- statement:
--   For every word width at least two, one can allocate a queue sentinel in seven instructions, append a detached entry in eight, and unlink a given entry in seven. The routines implement list append and deletion in the represented entry order. Between two disjoint queues the migration routine takes at most 15 instructions, moves the first entry of the source to the end of the destination, and returns its pointer. If the source is empty it returns word zero and leaves the heap unchanged. Migration preserves the payload of every block, the total resident space, and the two queues’ disjointness. All routines hold for arbitrary coins and uninitialized words.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.3, pp. 60–61, incremental rebuilding and Lemma A.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_01.hex_3b.Def_DynStrings_Supplement_TableQueue

open DynStrings.Supplement DynStrings.Supplement.TableQueue

theorem DynStrings.Supplement.table_queue_wordram {w : ℕ} :
    (∀ (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w),
    let f := run junk create ω ⟨0, m, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .ptr m.next ∧ f.mem.next = m.next + 1 ∧
      f.mem.coin = m.coin ∧ valid f.mem m.next [] ∧
      (∀ b ≠ m.next, f.mem.heap b = m.heap b) ∧
      ∃ B, f.mem.heap m.next = some B ∧ B.size = 2) ∧
    (∀ (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (root node : ℕ) (entries : List ℕ) (h : valid m root entries)
    (hn : hasLinks m node) (hnew : node ∉ root :: entries),
    let start := ((m.setReg 0 (.ptr root)).setReg 1 (.ptr node))
    let f := run junk append ω ⟨0, start, .running⟩ 8
    f.status = .halted ∧ valid f.mem root (entries ++ [node]) ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.heap = (insertTail m root (entries.getLastD root) node).heap) ∧
    (∀ (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (root node : ℕ) (xs ys : List ℕ) (h : valid m root (xs ++ node :: ys)),
    let f := run junk unlink ω ⟨0, m.setReg 0 (.ptr node), .running⟩ 7
    f.status = .halted ∧ valid f.mem root (xs ++ ys) ∧ f.mem.next = m.next ∧
      f.mem.coin = m.coin ∧ f.mem.heap = (bypass m (xs.getLastD root) (ys.headD root)).heap) ∧
    (∀ (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (src dst : ℕ) (old target : List ℕ)
    (hs : valid m src old) (hd : valid m dst target)
    (hdisj : List.Disjoint (src :: old) (dst :: target)),
    let start := (m.setReg 0 (.ptr src)).setReg 1 (.ptr dst)
    let f := run junk moveFirst ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧ f.mem.space = m.space ∧
      (∀ p i, 2 ≤ i → linkedCell f.mem p i = linkedCell m p i) ∧
      (match old with
      | [] => f.mem.regs 0 = .word 0 ∧ f.mem.heap = m.heap
      | node :: rest => f.mem.regs 0 = .ptr node ∧ valid f.mem src rest ∧
          valid f.mem dst (target ++ [node]) ∧
          List.Disjoint (src :: rest) (dst :: (target ++ [node])))) := by sorry
