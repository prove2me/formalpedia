-- Prove2me | Theorems.hex_20.hex_a8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_output_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_ledger_output_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T23:18:33.331688+00:00
-- url     : https://prove2.me/theorems/20a8ead8-0622-5f1c-939c-5a3573f75b40
-- title:
--   Correctness of packed output edits and position updates
-- statement:
--   The append and erase blocks preserve the packed output and maintain the row-position invariant. The erase block moves the last row into the removed position.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_ledger_output_specifications :
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep ledgerOwnerPointerCode)^[4*s.nr 2+13] s
    t.pc = 16 ∧ t.halted = false ∧
      t.nr 4 = ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j)) ∧
  (∀ (base : ℕ),
    (appendLedgerOutputCode base).length = 50) ∧
  (∀ (base : ℕ),
    (eraseLedgerOutputCode base).length = 77) ∧
  (∀ (base : ℕ),
    (appendLedgerOutputCode 0).map (relocateBranch base) = appendLedgerOutputCode base) ∧
  (∀ (base : ℕ),
    (eraseLedgerOutputCode 0).map (relocateBranch base) = eraseLedgerOutputCode base) ∧
  (∀ (s : ArithmeticState) (ticks j : ℕ)
    (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ)),
    ((arithmeticStep (eraseLedgerOutputCode 0))^[ticks] s).nr j = s.nr j) ∧
  (∀ (s : ArithmeticState) (ticks j : ℕ)
    (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ)),
    ((arithmeticStep (appendLedgerOutputCode 0))^[ticks] s).nr j = s.nr j) ∧
  (∀ {s t : ArithmeticState} (nat : ∀ i ≤ 3*s.nm 0, t.nm i = s.nm i)
    (real : t.rm = s.rm),
    readOutput t = readOutput s) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (node : 3*s.nm 0 < s.nr 44) (head : 3*s.nm 0 < s.nr 45)
    (next : 3*s.nm 0 < s.nm (s.nr 45+s.nr 41)),
    readOutput ((arithmeticStep linkLedgerRowCode)^[10] s) = readOutput s) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (prev : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41+s.nr 41))
    (next : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41)),
    readOutput ((arithmeticStep unlinkLedgerRowCode)^[9] s) = readOutput s) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (room : 3*(s.nm 0+1) < s.nr 56)
    (head : s.nr 56 ≤ s.nr 45) (node : s.nr 56 ≤ s.nr 44)
    (next : s.nr 56 ≤ s.nm (s.nr 45+s.nr 41))
    (headDistinct : s.nr 45+s.nr 41 ≠ s.nr 44)
    (headOwner : s.nr 45+s.nr 41 ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)),
    let t := (arithmeticStep (appendLedgerOutputCode 0))^[4*s.nr 2+47] s
    let p := s.nr 44
    let h := s.nr 45
    let d := s.nr 41
    let neighbor := s.nm (h+d)
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)
    let positions := Function.update (Function.update s.nm p (s.nm 0+1)) owner p
    let links := Function.update (Function.update (Function.update (Function.update
      positions (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
    readOutput t = readOutput s ++ [cachedRow s] ∧ t.pc = 50 ∧ t.halted = false ∧
    (∀ a, 3*(s.nm 0+1) < a → t.nm a = links a ∧ t.rm a = s.rm a)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (slot : ℕ) (position : s.nm (s.nr 44) = slot+1) (inside : slot < s.nm 0)
    (room : 3*s.nm 0 < s.nr 56) (victimHigh : s.nr 56 ≤ s.nr 44)
    (tailHigh : s.nr 56 ≤ s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0)))
    (nextHigh : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41))
    (prevHigh : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41+s.nr 41))
    (disjoint : let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (slot+1)
      let tailNode := s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))
      owner ≠ s.nr 44 ∧ s.nr 44+s.nr 41 ≠ owner ∧ s.nr 44+s.nr 41+s.nr 41 ≠ owner ∧
      s.nr 44+s.nr 41 ≠ s.nr 44 ∧ s.nr 44+s.nr 41+s.nr 41 ≠ s.nr 44 ∧
      s.nr 44+s.nr 41 ≠ tailNode ∧ s.nr 44+s.nr 41+s.nr 41 ≠ tailNode),
    let t := (arithmeticStep (eraseLedgerOutputCode 0))^[8*s.nr 2+71] s
    let d := s.nr 41
    let next := s.nm (s.nr 44+d)
    let prev := s.nm (s.nr 44+d+d)
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (slot+1)
    let tailNode := s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))
    let positions := Function.update (Function.update (Function.update s.nm owner tailNode) tailNode (slot+1)) (s.nr 44) 0
    let links := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t.halted = false ∧ (readOutput t).length = s.nm 0-1 ∧
    (∀ i < s.nm 0-1, (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
    t.pc = 77 ∧ (∀ a, 3*s.nm 0 < a → t.nm a = links a ∧ t.rm a = s.rm a)) ∧
  (∀ (node : ℕ → Prop) (owner : ℕ → ℕ) (s : ArithmeticState)
    (count : s.nm 0 = 0) (zero : ∀ a, node a → s.nm a = 0),
    LedgerPositions node owner s) ∧
  (∀ {node : ℕ → Prop} {owner : ℕ → ℕ} {s t : ArithmeticState}
    {p : ℕ} (index : LedgerPositions node owner s) (fresh : s.nm p = 0)
    (count : t.nm 0 = s.nm 0+1)
    (existing : ∀ i < s.nm 0, t.nm (owner (i+1)) = s.nm (owner (i+1)))
    (new : t.nm (owner (s.nm 0+1)) = p)
    (position : ∀ a, node a → t.nm a = if a = p then s.nm 0+1 else s.nm a),
    LedgerPositions node owner t) ∧
  (∀ {node : ℕ → Prop} {owner : ℕ → ℕ} {s t : ArithmeticState}
    {p tail i : ℕ} (index : LedgerPositions node owner s) (victim : node p) (last : node tail)
    (inside : i < s.nm 0) (pIndex : s.nm p = i+1) (tailIndex : s.nm tail = s.nm 0)
    (count : t.nm 0 = s.nm 0-1)
    (owners : ∀ j < s.nm 0-1,
      t.nm (owner (j+1)) = if j = i then tail else s.nm (owner (j+1)))
    (positions : ∀ a, node a → t.nm a = if a = p then 0 else if a = tail then i+1 else s.nm a),
    LedgerPositions node owner t) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (room : 3*(s.nm 0+1) < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (head : LedgerNode (s.nr 2) (s.nr 56) (s.nr 45))
    (next : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)))
    (fresh : s.nm (s.nr 44) = 0)
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s),
    let t := (arithmeticStep (appendLedgerOutputCode 0))^[4*s.nr 2+47] s
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (slot : ℕ) (position : s.nm (s.nr 44) = slot+1) (inside : slot < s.nm 0)
    (room : 3*s.nm 0 < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (victim : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (tail : LedgerNode (s.nr 2) (s.nr 56) (s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))))
    (next : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 44+s.nr 41)))
    (prev : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 44+s.nr 41+s.nr 41)))
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s),
    let t := (arithmeticStep (eraseLedgerOutputCode 0))^[8*s.nr 2+71] s
    let p := s.nr 44
    let d := s.nr 41
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
    let last := s.nm (owner (s.nm 0))
    let nextNode := s.nm (p+d)
    let prevNode := s.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.nm (owner (slot+1)) last) last (slot+1)) p 0
    let writes := Function.update (Function.update positions (prevNode+d) nextNode) (nextNode+d+d) prevNode
    t.pc = 77 ∧ t.halted = false ∧ t.nm 0 = s.nm 0-1 ∧
    (∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
    (∀ i, 3*s.nm 0 < i → t.nm i = writes i ∧ t.rm i = s.rm i) ∧
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) owner t) ∧
  (∀ {α : Type*} (key : α → ℕ) (before after : List α) (slot : ℕ)
    (valid : slot < before.length) (unique : (before.map key).Nodup)
    (size : after.length = before.length-1)
    (move : ∀ i < after.length, after[i]? =
      before[if i = slot then before.length-1 else i]?),
    after.Perm (before.filter fun e => key e ≠ key (before[slot]'valid))) ∧
  (∀ {α β : Type*} (key : α → ℕ) (project : α → β)
    (rows : List α) (after : List β) (slot : ℕ) (inside : slot < rows.length)
    (unique : (rows.map key).Nodup) (size : after.length = rows.length-1)
    (move : ∀ i < after.length, after[i]? = (rows.map project)[if i = slot then rows.length-1 else i]?),
    after.Perm ((rows.filter fun e => key e ≠ key (rows[slot]'inside)).map project)) := by sorry

end AdaptiveRefresh.Main.Reduction
