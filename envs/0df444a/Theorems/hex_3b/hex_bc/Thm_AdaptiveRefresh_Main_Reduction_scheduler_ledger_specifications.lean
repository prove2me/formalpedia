-- Prove2me | Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_ledger_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T22:27:12.793936+00:00
-- url     : https://prove2.me/theorems/3bbca51d-6fc4-5fca-8661-8370feb6215a
-- title:
--   Address separation and link updates in the scheduler ledger
-- statement:
--   Ledger address fields are distinct. The row-pointer and link instructions operate on the designated rows, and inserting or erasing a row preserves the per-piece list invariant.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_4d.hex_05.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedger

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private ledgerRowTransform ledgerLinks from Definitions.hex_4d.hex_05.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedger

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_ledger_specifications :
  (∀ {b offset slot index field slot' index' field' : ℕ}
    (hs : slot < 2^b) (ht : slot' < 2^b) (hf : field < 4) (hg : field' < 4)
    (eq : ledgerRowAddress b offset slot index field = ledgerRowAddress b offset slot' index' field'),
    slot = slot' ∧ index = index' ∧ field = field') ∧
  (∀ (b offset slot index field pos i key : ℕ),
    ledgerRowAddress b offset slot index field ≠ ledgerOwnerAddress b offset pos ∧
    ledgerRowAddress b offset slot index field ≠ ledgerLogAddress b offset i ∧
    ledgerOwnerAddress b offset pos ≠ ledgerLogAddress b offset i ∧
    ledgerRowAddress b offset slot index field ≠ contextAddress b 0 (offset+4*key)) ∧
  (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) ∧
  (∀ (b offset : ℕ),
    Function.Injective (ledgerOwnerAddress b offset)) ∧
  (∀ (b offset slot index field : ℕ),
    ledgerRowAddress b offset slot index (field+1) =
      ledgerRowAddress b offset slot index field + 8*2^b) ∧
  (∀ (b offset slot index field : ℕ),
    ledgerRowAddress b offset slot index 0 + field*(8*2^b) =
      ledgerRowAddress b offset slot index field) ∧
  (∀ {b offset slot slot' i j f g : ℕ}
    (fits : slot < 2^b) (fits' : slot' < 2^b) (low : f < 4) (low' : g < 4) (different : f ≠ g),
    ledgerRowAddress b offset slot i 0 + f*(8*2^b) ≠
      ledgerRowAddress b offset slot' j 0 + g*(8*2^b)) ∧
  (∀ {b offset address : ℕ} (h : LedgerNode b offset address),
    offset ≤ address) ∧
  (∀ {b offset address : ℕ} (h : LedgerNode b offset address) (i : ℕ),
    address ≠ ledgerOwnerAddress b offset i) ∧
  (∀ {b offset a p field : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (positive : 0 < field) (small : field < 4),
    a ≠ p+field*(8*2^b)) ∧
  (∀ {b offset a p f g : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (hf : f < 4) (hg : g < 4) (different : f ≠ g),
    a+f*(8*2^b) ≠ p+g*(8*2^b)) ∧
  (∀ {b offset slot i j : ℕ} (h : i < j),
    ledgerRowAddress b offset slot i 0 < ledgerRowAddress b offset slot j 0) ∧
  (∀ {b offset p field : ℕ} (pNode : LedgerNode b offset p)
    (i : ℕ),
    ledgerOwnerAddress b offset i ≠ p+field*(8*2^b)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 2*(4*s.nr 2+6)+9
    let t := (arithmeticStep ledgerRowPointerCode)^[ticks] s
    t.pc = 27 ∧ t.halted = false ∧
      t.nr 4 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 0) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep initializeLedgerHeadCode)^[4] s
    let h := s.nr 45
    let d := s.nr 41
    t.pc = 4 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update s.nm (h+d) h) (h+d+d) h ∧
      ∀ j ≠ 46, t.nr j = s.nr j) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep linkLedgerRowCode)^[10] s
    let h := s.nr 45
    let p := s.nr 44
    let d := s.nr 41
    let next := s.nm (h+d)
    t.pc = 10 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update (Function.update (Function.update
        s.nm (p+d) next) (p+d+d) h) (h+d) p) (next+d+d) p ∧
      ∀ j, j ≠ 46 → j ≠ 47 → j ≠ 48 → j ≠ 49 → t.nr j = s.nr j) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep unlinkLedgerRowCode)^[9] s
    let p := s.nr 44
    let d := s.nr 41
    let next := s.nm (p+d)
    let prev := s.nm (p+d+d)
    t.pc = 9 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update s.nm (prev+d) next) (next+d+d) prev ∧
      ∀ j, j ≠ 46 → j ≠ 47 → j ≠ 48 → j ≠ 49 → t.nr j = s.nr j) ∧
  (∀ {mem : ℕ → ℕ} {stride head : ℕ}
    (next : mem (head+stride) = head) (previous : mem (head+stride+stride) = head),
    LedgerCycle mem stride head []) ∧
  (∀ (mem : ℕ → ℕ) (stride head : ℕ) (nodes : List ℕ)
    (cycle : LedgerCycle mem stride head nodes),
    mem (head+stride) = nodes.headD head) ∧
  (∀ {mem next : ℕ → ℕ} {stride head : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (same : ∀ node ∈ head::nodes, next (node+stride) = mem (node+stride) ∧
      next (node+stride+stride) = mem (node+stride+stride)),
    LedgerCycle next stride head nodes) ∧
  (∀ {mem updated : ℕ → ℕ} {stride head node : ℕ} {before after : List ℕ}
    (cycle : LedgerCycle mem stride head (before++node::after))
    (unique : (head::(before++node::after)).Nodup)
    (writes : ∀ a ∈ head::(before++after),
      let next := mem (node+stride)
      let prev := mem (node+stride+stride)
      updated (a+stride) = (if a = prev then next else mem (a+stride)) ∧
      updated (a+stride+stride) = (if a = next then prev else mem (a+stride+stride))),
    LedgerCycle updated stride head (before++after)) ∧
  (∀ {mem : ℕ → ℕ} {stride head node : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes) (inside : node ∈ nodes),
    mem (node+stride) ∈ head::nodes ∧ mem (node+stride+stride) ∈ head::nodes) ∧
  (∀ {mem updated : ℕ → ℕ} {stride head node : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (unique : (head::node::nodes).Nodup)
    (headNext : updated (head+stride) = node)
    (nodePrev : updated (node+stride+stride) = head)
    (nodeNext : updated (node+stride) = nodes.headD head)
    (firstPrev : updated (nodes.headD head+stride+stride) = node)
    (frameNext : ∀ p ∈ nodes, updated (p+stride) = mem (p+stride))
    (framePrev : ∀ p ∈ head::nodes, p ≠ nodes.headD head → updated (p+stride+stride) = mem (p+stride+stride)),
    LedgerCycle updated stride head (node::nodes)) := by sorry

end AdaptiveRefresh.Main.Reduction
