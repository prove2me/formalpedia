-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_replay_frame_batch_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T15:36:06.766135+00:00
-- url     : https://prove2.me/submissions/ddd9676a-41fd-4db3-9f5c-508ce5d22bc8

import Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_b9.hex_8c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_directory_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution
import Definitions.hex_1e.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerBirthInput
import Theorems.hex_b4.hex_2a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_prepass_execution_specifications
import Theorems.hex_75.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_execution_specifications
import Theorems.hex_5d.hex_5c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_packed_row_specifications
import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_ec.hex_c6.Thm_AdaptiveRefresh_Main_Reduction_scheduler_calibration_specifications
import Theorems.hex_54.hex_05.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_table_specifications
import Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows
import Theorems.hex_20.hex_a8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_output_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Definitions.hex_3c.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant
import Theorems.hex_9a.hex_f2.Thm_AdaptiveRefresh_Main_Reduction_scheduler_pass_invariant_specifications
import Theorems.hex_f9.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_ledger_frame_specification
import Theorems.hex_4a.hex_db.Thm_AdaptiveRefresh_Main_Reduction_scheduler_first_replay_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications

set_option linter.unusedVariables false

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch

private theorem SchedulerLedgerContents.ledgerRowErase_owner_row : (∀ {s : ArithmeticState}
    {row : ℕ → ℕ → Option Edge} {nodes : ℕ → List ℕ}
    (book : SchedulerLedgerContents s row nodes)
    (position slot index : ℕ) (inside : position < s.nm 0) (fits : slot < 2^s.nr 2)
    (owner : s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (position+1)) =
      ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0),
    (readOutput s)[position]? = row slot index) :=
  scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.1

private theorem ledgerRowErase_ledgerRowAddress_injective : (∀ {b offset slot index field slot' index' field' : ℕ}
    (hs : slot < 2^b) (ht : slot' < 2^b) (hf : field < 4) (hg : field' < 4)
    (eq : ledgerRowAddress b offset slot index field = ledgerRowAddress b offset slot' index' field'),
    slot = slot' ∧ index = index' ∧ field = field') :=
  scheduler_ledger_specifications.1

private theorem ledgerRowErase_ledgerOwnerAddress_injective : (∀ (b offset : ℕ),
    Function.Injective (ledgerOwnerAddress b offset)) :=
  scheduler_ledger_specifications.2.2.2.1

private theorem ledgerRowErase_ledger_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

private theorem LedgerNode.ledgerRowErase_ne_owner : (∀ {b offset address : ℕ} (h : LedgerNode b offset address) (i : ℕ),
    address ≠ ledgerOwnerAddress b offset i) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.ledgerRowErase_link_disjoint : (∀ {b offset a p f g : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (hf : f < 4) (hg : g < 4) (different : f ≠ g),
    a+f*(8*2^b) ≠ p+g*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.ledgerRowErase_owner_ne_link : (∀ {b offset p field : ℕ} (pNode : LedgerNode b offset p)
    (i : ℕ),
    ledgerOwnerAddress b offset i ≠ p+field*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.ledgerRowErase_ne_link : (∀ {b offset a p field : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (positive : 0 < field) (small : field < 4),
    a ≠ p+field*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.ledgerRowErase_above : (∀ {b offset address : ℕ} (h : LedgerNode b offset address),
    offset ≤ address) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.1

private theorem LedgerCycle.ledgerRowErase_congr : (∀ {mem next : ℕ → ℕ} {stride head : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (same : ∀ node ∈ head::nodes, next (node+stride) = mem (node+stride) ∧
      next (node+stride+stride) = mem (node+stride+stride)),
    LedgerCycle next stride head nodes) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem LedgerCycle.ledgerRowErase_erase : (∀ {mem updated : ℕ → ℕ} {stride head node : ℕ} {before after : List ℕ}
    (cycle : LedgerCycle mem stride head (before++node::after))
    (unique : (head::(before++node::after)).Nodup)
    (writes : ∀ a ∈ head::(before++after),
      let next := mem (node+stride)
      let prev := mem (node+stride+stride)
      updated (a+stride) = (if a = prev then next else mem (a+stride)) ∧
      updated (a+stride+stride) = (if a = next then prev else mem (a+stride+stride))),
    LedgerCycle updated stride head (before++after)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem LedgerCycle.ledgerRowErase_neighbors : (∀ {mem : ℕ → ℕ} {stride head node : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes) (inside : node ∈ nodes),
    mem (node+stride) ∈ head::nodes ∧ mem (node+stride+stride) ∈ head::nodes) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem SchedulerLedgerContents.erase {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes nextNodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index position : ℕ) (fits : slot < 2^s.nr 2)
    (indexed : s.nm (ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0) = position+1)
    (inside : position < s.nm 0)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (count : t.nm 0 = s.nm 0-1)
    (lookup : ∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = position then s.nm 0-1 else i]?)
    (positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (owners : ∀ i < t.nm 0, t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)) =
      s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) ((if i = position then s.nm 0-1 else i)+1)))
    (cycles : ∀ ctx, 2 ≤ ctx → ctx < s.nr 59 →
      let head := ledgerRowAddress (s.nr 2) (s.nr 56) ctx 0 0
      (head::nextNodes ctx).Nodup ∧ LedgerCycle t.nm (8*2^s.nr 2) head (nextNodes ctx) ∧
      (∀ i, ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0 ∈ nextNodes ctx ↔
        (ledgerEraseRow row slot index ctx i).isSome = true) ∧
      (∀ addr ∈ nextNodes ctx, ∃ i, addr = ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0)) :
    SchedulerLedgerContents t (ledgerEraseRow row slot index) nextNodes := by
  let key := ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
  let previous (i : ℕ) := if i = position then s.nm 0-1 else i
  have oldOwner : s.nm (owner (position+1)) = key :=
    ((book.positions key position ⟨slot,index+1,fits,rfl⟩).mp indexed).2
  have bounds (i : ℕ) (hi : i < t.nm 0) : previous i < s.nm 0 ∧ previous i ≠ position := by
    dsimp [previous]
    split <;> omega
  have erased (ctx j : ℕ) : ledgerEraseRow row slot index ctx j =
      if ctx = slot ∧ j = index then none else row ctx j := by
    by_cases h : ctx = slot
    · subst ctx
      simp [ledgerEraseRow,Function.update_apply]
    · simp [ledgerEraseRow,Function.update_apply,h]
  have distinctOwner (i : ℕ) (hi : i < t.nm 0) : s.nm (owner (previous i+1)) ≠ key := by
    intro equal
    have atOld := (book.positions key (previous i) ⟨slot,index+1,fits,rfl⟩).mpr ⟨(bounds i hi).1,equal⟩
    have before : s.nm key = position+1 := indexed
    exact (bounds i hi).2 (Nat.add_right_cancel (atOld.symm.trans before))
  refine ⟨by simpa [bits,floor] using positions,?_,?_,?_⟩
  · intro ctx j hc
    rw [bits] at hc
    simp only [bits,floor]
    cases h : ledgerEraseRow row slot index ctx j with
    | none =>
      let addr := ledgerRowAddress (s.nr 2) (s.nr 56) ctx (j+1) 0
      have node : LedgerNode (s.nr 2) (s.nr 56) addr := ⟨ctx,j+1,hc,rfl⟩
      change t.nm addr = 0
      by_contra positive
      let i := t.nm addr-1
      have atI : t.nm addr = i+1 := by dsimp [i]; omega
      obtain ⟨stays,ownerAt⟩ := (positions addr i node).mp atI
      have original : s.nm (owner (previous i+1)) = addr := by
        simpa [owners i stays,previous,owner] using ownerAt
      have different : ¬ (ctx = slot ∧ j = index) := by
        rintro ⟨rfl,rfl⟩
        exact distinctOwner i stays original
      rw [erased,if_neg different] at h
      have old := book.ledgerRowErase_owner_row (previous i) ctx j (bounds i stays).1 hc original
      rw [h,List.getElem?_eq_getElem (by simpa [readOutput] using (bounds i stays).1)] at old
      contradiction
    | some edge =>
      have neq : ¬ (ctx = slot ∧ j = index) := by
        intro same
        rw [erased,if_pos same] at h
        contradiction
      rw [erased,if_neg neq] at h
      have data := book.rows ctx j hc
      rw [h] at data
      obtain ⟨old,atOld,edgeAt⟩ := data
      let addr := ledgerRowAddress (s.nr 2) (s.nr 56) ctx (j+1) 0
      have node : LedgerNode (s.nr 2) (s.nr 56) addr := ⟨ctx,j+1,hc,rfl⟩
      obtain ⟨oldInside,oldAt⟩ := (book.positions addr old node).mp atOld
      have other : old ≠ position := by
        intro same
        rw [same,oldOwner] at oldAt
        have equal := ledgerRowErase_ledgerRowAddress_injective fits hc (by decide) (by decide) oldAt
        exact neq ⟨equal.1.symm,by omega⟩
      let i := if old+1 = s.nm 0 then position else old
      have stays : i < t.nm 0 := by
        dsimp [i]
        split <;> omega
      have source : previous i = old := by
        by_cases last : old+1 = s.nm 0
        · simp [previous,i,last]; omega
        · simp [previous,i,last,other]
      have ownerAt : t.nm (owner (i+1)) = addr := by
        rw [owners i stays]
        change s.nm (owner (previous i+1)) = addr
        rwa [source]
      refine ⟨i,(positions addr i node).mpr ⟨stays,ownerAt⟩,?_⟩
      rw [lookup i stays]
      change (readOutput s)[previous i]? = some edge
      rwa [source]
  · intro i hi
    obtain ⟨ctx,j,hc,present,source⟩ := book.owners (previous i) (bounds i hi).1
    have neq : ¬ (ctx = slot ∧ j = index) := by
      rintro ⟨rfl,rfl⟩
      exact distinctOwner i hi source
    refine ⟨ctx,j,by simpa [bits] using hc,by simpa [erased,neq] using present,?_⟩
    simpa [bits,floor,← show previous i = _ from rfl] using (owners i hi).trans source
  · simpa [bits,floor,nextSlot] using cycles

private theorem SchedulerLedgerContents.erase_physical {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index position : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (roomSlots : s.nr 59 ≤ 2^s.nr 2)
    (present : (row slot index).isSome = true)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (ready : SchedulerEraseRow s position)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (count : t.nm 0 = s.nm 0-1)
    (lookup : ∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = position then s.nm 0-1 else i]?)
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (changes : let p := s.nr 44
      let d := s.nr 41
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let last := s.nm (owner (s.nm 0))
      let next := s.nm (p+d)
      let prev := s.nm (p+d+d)
      let positions := Function.update (Function.update (Function.update s.nm (owner (position+1)) last)
        last (position+1)) p 0
      let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
      ∀ i, s.nr 56 ≤ i → t.nm i = writes i ∧ t.rm i = s.rm i) :
    SchedulerLedgerContents t (ledgerEraseRow row slot index)
      (Function.update nodes slot ((nodes slot).erase (s.nr 44))) := by
  let p := s.nr 44
  let d := 8*2^s.nr 2
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
  let last := s.nm (owner (s.nm 0))
  let next := s.nm (p+d)
  let prev := s.nm (p+d+d)
  let isNode := LedgerNode (s.nr 2) (s.nr 56)
  let pos := Function.update (Function.update (Function.update s.nm (owner (position+1)) last) last (position+1)) p 0
  let writes := Function.update (Function.update pos (prev+d) next) (next+d+d) prev
  have write (i : ℕ) (hi : s.nr 56 ≤ i) : t.nm i = writes i := by
    dsimp only at changes
    simpa only [ready.stride,p,d,owner,last,next,prev,pos,writes] using (changes i hi).1
  have prevNode : isNode prev := by simpa only [prev,p,d,ready.stride] using ready.prev
  have nextNode : isNode next := by simpa only [next,p,d,ready.stride] using ready.next
  have lastNode : isNode last := ready.last
  have atKey : p = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0 := pointer
  have ownerMove (i : ℕ) (hi : i < t.nm 0) :
      t.nm (owner (i+1)) = s.nm (owner ((if i = position then s.nm 0-1 else i)+1)) := by
    have a : s.nr 56 ≤ owner (i+1) := by
      unfold owner ledgerOwnerAddress
      exact ledgerRowErase_ledger_address_outside_io (by omega)
    have noVictim : owner (i+1) ≠ p := (ready.node.ledgerRowErase_ne_owner (i+1)).symm
    have noLast : owner (i+1) ≠ last := (lastNode.ledgerRowErase_ne_owner (i+1)).symm
    have noNext : owner (i+1) ≠ next+d+d := by
      simpa only [d,Nat.two_mul,Nat.add_assoc] using nextNode.ledgerRowErase_owner_ne_link (field := 2) (i+1)
    have noPrev : owner (i+1) ≠ prev+d := by
      simpa only [d,Nat.one_mul] using prevNode.ledgerRowErase_owner_ne_link (field := 1) (i+1)
    rw [write _ a]
    change (Function.update (Function.update pos (prev+d) next) (next+d+d) prev) (owner (i+1)) = _
    rw [Function.update_of_ne noNext,Function.update_of_ne noPrev]
    change (Function.update (Function.update (Function.update s.nm (owner (position+1)) last)
      last (position+1)) p 0) (owner (i+1)) = _
    rw [Function.update_of_ne noVictim,Function.update_of_ne noLast]
    by_cases same : i = position
    · subst i
      simp [last,show s.nm 0-1+1 = s.nm 0 by have := ready.inside; omega]
    · have different : owner (i+1) ≠ owner (position+1) := by
        intro eq
        have := ledgerRowErase_ledgerOwnerAddress_injective (s.nr 2) (s.nr 56) eq
        omega
      simp [same,Function.update_of_ne different]
  have links (a : ℕ) (node : isNode a) :
      t.nm (a+d) = (if a = prev then next else s.nm (a+d)) ∧
      t.nm (a+d+d) = (if a = next then prev else s.nm (a+d+d)) := by
    have nodeAt (b : ℕ) (h : isNode b) :
        a+d ≠ b ∧ a+d+d ≠ b := ⟨
      by simpa [d] using (h.ledgerRowErase_ne_link node (field := 1) (by decide) (by decide)).symm,
      by simpa [d,Nat.two_mul,Nat.add_assoc] using (h.ledgerRowErase_ne_link node (field := 2) (by decide) (by decide)).symm⟩
    have lc : a+d ≠ next+d+d := by
      simpa [d,Nat.two_mul,Nat.add_assoc] using node.ledgerRowErase_link_disjoint nextNode
        (f := 1) (g := 2) (by decide) (by decide) (by decide)
    have rc : a+d+d ≠ prev+d := by
      simpa [d,Nat.two_mul,Nat.add_assoc] using node.ledgerRowErase_link_disjoint prevNode
        (f := 2) (g := 1) (by decide) (by decide) (by decide)
    have ownerLeft : a+d ≠ owner (position+1) := by
      simpa only [d,Nat.one_mul] using (node.ledgerRowErase_owner_ne_link (field := 1) (position+1)).symm
    have ownerRight : a+d+d ≠ owner (position+1) := by
      simpa only [d,Nat.two_mul,Nat.add_assoc] using (node.ledgerRowErase_owner_ne_link (field := 2) (position+1)).symm
    have matchesLeft : a+d = prev+d ↔ a = prev :=
      ⟨Nat.add_right_cancel, fun eq => congrArg (·+d) eq⟩
    have matchesRight : a+d+d = next+d+d ↔ a = next :=
      ⟨fun eq => Nat.add_right_cancel (Nat.add_right_cancel eq),fun eq => congrArg (fun x => x+d+d) eq⟩
    constructor
    · rw [write (a+d) (node.ledgerRowErase_above.trans (Nat.le_add_right _ _))]
      change (Function.update (Function.update pos (prev+d) next) (next+d+d) prev) (a+d) = _
      rw [Function.update_of_ne lc]
      simp only [Function.update_apply,matchesLeft]
      split
      · rfl
      · change pos (a+d) = _
        unfold pos
        rw [Function.update_of_ne (nodeAt p ready.node).1,
          Function.update_of_ne (nodeAt last lastNode).1,Function.update_of_ne ownerLeft]
    · rw [write (a+d+d) ((node.ledgerRowErase_above.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))]
      change (Function.update (Function.update pos (prev+d) next) (next+d+d) prev) (a+d+d) = _
      simp only [Function.update_apply,matchesRight]
      split
      · rfl
      · unfold pos
        rw [Function.update_of_ne (nodeAt p ready.node).2,
          Function.update_of_ne (nodeAt last lastNode).2,Function.update_of_ne ownerRight]
  have slotFits := allocated.2.trans_le roomSlots
  apply book.erase slot index position slotFits (by simpa [← pointer] using ready.indexed) ready.inside
    bits floor nextSlot count lookup packed ownerMove
  intro ctx lower upper
  let h := ledgerRowAddress (s.nr 2) (s.nr 56) ctx 0 0
  let ns := nodes ctx
  have ctxFits := upper.trans_le roomSlots
  obtain ⟨unique,cycle,contains,typed⟩ := book.ring ctx lower upper
  have origin (a : ℕ) (ha : a ∈ h::ns) : ∃ j, a = ledgerRowAddress (s.nr 2) (s.nr 56) ctx j 0 := by
    rcases List.mem_cons.mp ha with atHead | atRow
    · exact ⟨0,atHead⟩
    · obtain ⟨j,eq⟩ := typed a atRow
      exact ⟨j+1,eq⟩
  have isRow (a : ℕ) (ha : a ∈ h::ns) : isNode a := by
    obtain ⟨j,eq⟩ := origin a ha
    exact ⟨ctx,j,ctxFits,eq⟩
  by_cases same : ctx = slot
  · subst ctx
    have victimIn : p ∈ nodes slot := by rw [atKey]; exact (contains index).mpr present
    obtain ⟨left,right,decompose⟩ := List.append_of_mem victimIn
    have remains : (nodes slot).erase p = left++right := by
      rw [decompose]
      have noLeft : p ∉ left := by
        have distinct := (List.nodup_cons.mp unique).2
        rw [decompose,List.nodup_append] at distinct
        exact fun hit => distinct.2.2 p hit p (by simp) rfl
      rw [List.erase_append_right _ noLeft,List.erase_cons_head]
    have newCycle : LedgerCycle t.nm d h (left++right) := by
      apply LedgerCycle.ledgerRowErase_erase (mem := s.nm) (node := p)
      · simpa only [decompose] using cycle
      · simpa only [decompose] using unique
      · intro a ha
        have old : a ∈ h::nodes slot := by
          rw [decompose]
          simp only [List.mem_cons,List.mem_append] at ha ⊢
          tauto
        exact links a (isRow a old)
    have remainingRows : (nodes slot).erase (s.nr 44) = left++right := remains
    simp only [Function.update_self,remainingRows]
    refine ⟨?_,newCycle,?_,?_⟩
    · have old := unique
      rw [decompose] at old
      have dropped : right.Sublist (p::right) := List.Sublist.cons p (List.Sublist.refl right)
      exact old.sublist (List.Sublist.cons_cons h (dropped.append_left left))
    · intro j
      let address := ledgerRowAddress (s.nr 2) (s.nr 56) slot (j+1) 0
      have membership : address ∈ left++right ↔ address ∈ nodes slot ∧ address ≠ p := by
        rw [← remains]
        simpa only [and_comm] using (List.nodup_cons.mp unique).2.mem_erase_iff (a := address) (b := p)
      have equal : address = p ↔ j = index := by
        rw [atKey]
        exact ⟨fun eq => by have hi := (ledgerRowErase_ledgerRowAddress_injective slotFits slotFits (by decide) (by decide) eq).2.1; omega,
          fun h => by simp [address,h]⟩
      change address ∈ left++right ↔ _
      rw [membership,contains]
      by_cases same : j = index
      · simp [ledgerEraseRow,same,equal.mpr same,Function.update_apply]
      · have other : address ≠ p := fun eq => same (equal.mp eq)
        simp [ledgerEraseRow,same,other,Function.update_apply]
    · intro a inside
      apply typed a
      rw [decompose]
      simp only [List.mem_append,List.mem_cons] at inside ⊢
      tauto
  · simp only [Function.update_of_ne same]
    refine ⟨unique,cycle.ledgerRowErase_congr ?_,?_,typed⟩
    · intro a ha
      have inVictim : next ∈ ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0::nodes slot ∧
          prev ∈ ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0::nodes slot := by
        have victimRing := book.ring slot allocated.1 allocated.2
        have inPiece : p ∈ nodes slot := by rw [atKey]; exact (victimRing.2.2.1 index).mpr present
        exact victimRing.2.1.ledgerRowErase_neighbors inPiece
      obtain ⟨j,eq⟩ := origin a ha
      have separate (b : ℕ) (hb : b ∈ ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0::nodes slot) : a ≠ b := by
        have other (b : ℕ) (hb : b ∈ ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0::nodes slot) :
            ∃ k, b = ledgerRowAddress (s.nr 2) (s.nr 56) slot k 0 := by
          rcases List.mem_cons.mp hb with isHead | member
          · exact ⟨0,isHead⟩
          · obtain ⟨i,isNode⟩ := (book.ring slot allocated.1 allocated.2).2.2.2 b member
            exact ⟨i+1,isNode⟩
        obtain ⟨k,atK⟩ := other b hb
        intro hit
        rw [eq,atK] at hit
        exact same (ledgerRowErase_ledgerRowAddress_injective ctxFits slotFits (by decide) (by decide) hit).1
      simpa only [if_neg (separate _ inVictim.1),if_neg (separate _ inVictim.2)] using links a (isRow a ha)
    · simpa only [ledgerEraseRow,Function.update_of_ne same] using contains

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch

private theorem AdaptiveRefresh.Main.Reduction.scheduler_ledger_row_erase_specifications :
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes nextNodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index position : ℕ) (fits : slot < 2^s.nr 2)
    (indexed : s.nm (ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0) = position+1)
    (inside : position < s.nm 0)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (count : t.nm 0 = s.nm 0-1)
    (lookup : ∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = position then s.nm 0-1 else i]?)
    (positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (owners : ∀ i < t.nm 0, t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)) =
      s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) ((if i = position then s.nm 0-1 else i)+1)))
    (cycles : ∀ ctx, 2 ≤ ctx → ctx < s.nr 59 →
      let head := ledgerRowAddress (s.nr 2) (s.nr 56) ctx 0 0
      (head::nextNodes ctx).Nodup ∧ LedgerCycle t.nm (8*2^s.nr 2) head (nextNodes ctx) ∧
      (∀ i, ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0 ∈ nextNodes ctx ↔
        (ledgerEraseRow row slot index ctx i).isSome = true) ∧
      (∀ addr ∈ nextNodes ctx, ∃ i, addr = ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0)),
    SchedulerLedgerContents t (ledgerEraseRow row slot index) nextNodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index position : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (roomSlots : s.nr 59 ≤ 2^s.nr 2)
    (present : (row slot index).isSome = true)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (ready : SchedulerEraseRow s position)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (count : t.nm 0 = s.nm 0-1)
    (lookup : ∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = position then s.nm 0-1 else i]?)
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (changes : let p := s.nr 44
      let d := s.nr 41
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let last := s.nm (owner (s.nm 0))
      let next := s.nm (p+d)
      let prev := s.nm (p+d+d)
      let positions := Function.update (Function.update (Function.update s.nm (owner (position+1)) last)
        last (position+1)) p 0
      let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
      ∀ i, s.nr 56 ≤ i → t.nm i = writes i ∧ t.rm i = s.rm i),
    SchedulerLedgerContents t (ledgerEraseRow row slot index)
      (Function.update nodes slot ((nodes slot).erase (s.nr 44)))) :=
  ⟨@SchedulerLedgerContents.erase, @SchedulerLedgerContents.erase_physical⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
open VehicleRoutingSurvey.Routing


namespace AdaptiveRefresh.Main.Reduction

open private retireHeadTest from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

private theorem ChildInputArrays.frameHandlers_preserve_input : (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ i < s.nr 56, t.nm i = s.nm i) (real : ∀ i < s.nr 56, t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.1
open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem frameHandlerImported_schedulerAbsoluteCore_run : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) :=
  scheduler_online_block_specifications.1

private theorem frameHandlerImported_schedulerPark_correct : (∀ (pre post : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s : ArithmeticState) (childPC : ℕ) (hp : s.pc = pre.length) (hl : s.halted = false)
    (fits : s.nr 1 < 2^s.nr 2) (supported : RegistersSupported regs (activeChildState s childPC))
    (prefixRoom : metadataHead s+9 ≤ s.nr 56),
    let P := pre ++ schedulerParkCode pre.length regs ++ post
    let ticks := regs.length*(4*s.nr 2+11)+24
    let t := (arithmeticStep P)^[ticks] s
    t.pc = pre.length+14*regs.length+24 ∧ t.halted = false ∧
      StoredChild regs t (activeChildState s childPC) ∧
      (∀ j : Fin 9, t.nm (metadataHead s+j.val) = s.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j → t.nr j = s.nr j) ∧
      (∀ i < s.nr 56, i < metadataHead s ∨ metadataHead s+9 ≤ i → t.nm i = s.nm i ∧ t.rm i = s.rm i) ∧
      (∀ i, 0 < s.nr 1 → (∀ k, i ≠ 8*k+5) →
        contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i ∧
        contextBankView t.rm (s.nr 56) (s.nr 2) 0 i = contextBankView s.rm (s.nr 56) (s.nr 2) 0 i) ∧
      (∀ i, 0 < s.nr 1 → let a := contextAddress (s.nr 2) 0 (s.nr 56+8*i+5)
        a < s.nr 40 → t.nm a = s.nm a) ∧
      (∀ ctx < 2^s.nr 2, ctx ≠ s.nr 1 → 0 < ctx → ∀ i,
        contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
        contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i) ∧
      t.rr 62 = s.rr 62) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem frameHandlerImported_schedulerMount_correct : (∀ (pre post : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s q : ArithmeticState) (hp : s.pc = pre.length) (hl : s.halted = false)
    (parked : StoredChild regs s q) (supported : RegistersSupported regs (activeChildState s 0)),
    let P := pre ++ schedulerMountCode pre.length regs ++ post
    let t := (arithmeticStep P)^[24+regs.length*(4*s.nr 2+11)] s
    t.pc = pre.length+24+14*regs.length ∧ t.halted = false ∧ activeChildState t q.pc = q ∧
      (∀ j : Fin 9, t.nr (childMetadataRegisters[j.val]'j.isLt) = s.nm (metadataHead s+j.val)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.nr j = s.nr j) ∧
      t.rr 62 = s.rr 62) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem frameHandlerImported_pieceDirectoryCode_correct : (∀ (s : ArithmeticState) (store : Bool)
    (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep (pieceDirectoryCode store))^[4*s.nr 2+10] s
    let a := pieceDirectoryAddress s (s.nr 27)
    t.pc = 13 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 4 = a ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 8 < j → j ≠ 26 → t.nr j = s.nr j) ∧
      (if store then t.nm = Function.update s.nm a (s.nr 26)
       else t.nm = s.nm ∧ t.nr 26 = s.nm a)) :=
  scheduler_directory_specifications.2.2.2

private theorem frameHandlerImported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem frameHandlerImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.1

private theorem frameHandlerImported_childDeletionCode_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (separate : s.nr 17 + s.nr 21 ≤ s.nr 19) (room : s.nr 19+2 ≤ s.nr 56),
    let t := (arithmeticStep childDeletionCode)^[6] s
    ChildInputArrays t n m η G ([1,s.nr 15],[]) ∧ t.pc = 6 ∧ t.halted = false ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i, i < s.nr 19 ∨ s.nr 19+2 ≤ i → t.nm i = s.nm i) ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.nr j = s.nr j)) :=
  scheduler_edit_dispatch_specifications.2.2.2.2.2.2.2

private theorem resumeDispatch_fetch (leading : List ArithmeticInstruction)
    (target : ℕ) (rest : List ℕ) :
    let p := leading ++ resumeDispatchCode leading.length (target :: rest)
    p[leading.length]? = some (.natConst 55 target) ∧
      p[leading.length + 1]? = some (.natBranch 54 55 (leading.length + 2) (leading.length + 3)) ∧
      p[leading.length + 2]? = some (.natBranch 55 54 target (leading.length + 3)) := by
  dsimp only
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [resumeDispatchCode]

private theorem resumeDispatch_skip {p : List ArithmeticInstruction} {s : ArithmeticState}
    {pc target : ℕ} (hp : s.pc = pc) (hh : s.halted = false)
    (hSaved : target < s.nr 54)
    (h0 : p[pc]? = some (.natConst 55 target))
    (h1 : p[pc + 1]? = some (.natBranch 54 55 (pc + 2) (pc + 3))) :
    (arithmeticStep p)^[2] s =
      {s with pc := pc + 3, nr := Function.update s.nr 55 target} := by
  simp [Function.iterate_succ_apply', arithmeticStep, hp, hh, h0, h1, not_le.mpr hSaved]

private theorem resumeDispatch_hit {p : List ArithmeticInstruction} {s : ArithmeticState}
    {pc target : ℕ} (hp : s.pc = pc) (hh : s.halted = false)
    (hSaved : s.nr 54 = target)
    (h0 : p[pc]? = some (.natConst 55 target))
    (h1 : p[pc + 1]? = some (.natBranch 54 55 (pc + 2) (pc + 3)))
    (h2 : p[pc + 2]? = some (.natBranch 55 54 target (pc + 3))) :
    (arithmeticStep p)^[3] s =
      {s with pc := target, nr := Function.update s.nr 55 target} := by
  simp [Function.iterate_succ_apply', arithmeticStep, hp, hh, h0, h1, h2, hSaved]


private theorem frameHandlerChecked_resumeDispatchCode_correct (leading : List ArithmeticInstruction) (before after : List ℕ)
    (target : ℕ) (s : ArithmeticState) (hp : s.pc = leading.length) (hh : s.halted = false)
    (hSaved : s.nr 54 = target) (hBefore : ∀ t ∈ before, t < target) :
    let p := leading ++ resumeDispatchCode leading.length (before ++ target :: after)
    let u := (arithmeticStep p)^[2 * before.length + 3] s
    u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
      u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r := by
  induction before generalizing leading s with
  | nil =>
    obtain ⟨h0, h1, h2⟩ := resumeDispatch_fetch leading target after
    have he := resumeDispatch_hit hp hh hSaved h0 h1 h2
    dsimp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
    rw [he]
    exact ⟨rfl, hh, rfl, rfl, rfl, fun r hr => Function.update_of_ne hr _ _⟩
  | cons head before ih =>
    let pc := leading.length
    let next := leading ++ [.natConst 55 head,
      .natBranch 54 55 (pc + 2) (pc + 3), .natBranch 55 54 head (pc + 3)]
    let p := leading ++ resumeDispatchCode pc (head :: (before ++ target :: after))
    let s' := {s with pc := pc + 3, nr := Function.update s.nr 55 head}
    obtain ⟨h0, h1, _⟩ := resumeDispatch_fetch leading head (before ++ target :: after)
    have hSmall : head < s.nr 54 := by rw [hSaved]; exact hBefore head (by simp)
    have hSkip : (arithmeticStep p)^[2] s = s' := resumeDispatch_skip hp hh hSmall h0 h1
    have hNext : next.length = pc + 3 := by simp [next, pc]
    have hSame : next ++ resumeDispatchCode next.length (before ++ target :: after) = p := by
      rw [hNext]
      simp [next, p, resumeDispatchCode, List.append_assoc]
    have hRun := ih next s' hNext.symm hh
      (by simp [s', hSaved]) (fun t ht => hBefore t (List.mem_cons_of_mem head ht))
    dsimp only at hRun
    rw [hSame] at hRun
    have hTime : 2 * (head :: before).length + 3 = (2 * before.length + 3) + 2 := by
      simp only [List.length_cons]
      omega
    change let u := (arithmeticStep p)^[2 * (head :: before).length + 3] s;
      u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
        u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r
    dsimp only
    rw [hTime, Function.iterate_add_apply, hSkip]
    obtain ⟨hPc, hLive, hNat, hReal, hRR, hReg⟩ := hRun
    refine ⟨hPc, hLive, hNat, hReal, hRR, fun r hr => (hReg r hr).trans ?_⟩
    exact Function.update_of_ne hr _ _

private def selectPieceCore (base : ℕ) : List ArithmeticInstruction :=
  [.natAdd 27 27 27] ++ (pieceDirectoryCode false).map (relocateBranch (base+1)) ++
    [.natConst 8 0,.natAdd 1 26 8]

set_option maxHeartbeats 650000 in
private theorem selectPieceCore_correct (base : ℕ) (s : ArithmeticState)
    (pc : s.pc = base) (live : s.halted = false) :
    let code := List.replicate base .halt ++ selectPieceCore base
    let t := (arithmeticStep code)^[4*s.nr 2+13] s
    let address := pieceContextAddress s (s.nr 27)
    t.pc = base+16 ∧ t.halted = false ∧ t.nr 4 = address ∧ t.nr 26 = s.nm address ∧ t.nr 1 = s.nm address ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 2 = s.nr 2 ∧
    (∀ j, 8 < j → j ≠ 26 → j ≠ 27 → t.nr j = s.nr j) := by
  let padding := List.replicate base ArithmeticInstruction.halt
  let front := padding ++ [ArithmeticInstruction.natAdd 27 27 27]
  let tail : List ArithmeticInstruction := [.natConst 8 0,.natAdd 1 26 8]
  let code := padding ++ selectPieceCore base
  let run := arithmeticStep code
  let u := {s with pc := 0,nr := Function.update s.nr 27 (2*s.nr 27)}
  have paddingLen : padding.length = base := List.length_replicate
  have frontLen : front.length = base+1 := by simp [front,paddingLen]
  have fetch (i : ℕ) : code[base+i]? = (selectPieceCore base)[i]? := by
    rw [List.getElem?_append_right (show padding.length ≤ base+i by rw [paddingLen]; omega),
      paddingLen,Nat.add_sub_cancel_left]
  have firstFetch : code[base]? = some (.natAdd 27 27 27) := by simpa using (fetch 0).trans (by rfl)
  have first : run s = shiftPC front.length u := by
    simp [run,arithmeticStep,pc,live,firstFetch,shiftPC,frontLen,u,Nat.two_mul]
  let middle := 4*s.nr 2+10
  let q := (arithmeticStep (pieceDirectoryCode false))^[middle] u
  obtain ⟨pos,alive,_,bits,_,addressAt,real,realRegs,keep,nat,value⟩ := frameHandlerImported_pieceDirectoryCode_correct u false rfl live
  have placement : front ++ (pieceDirectoryCode false).map (relocateBranch front.length) ++ tail = code := by
    simp only [frontLen,front,tail,code,selectPieceCore,List.append_assoc]
  have lookup : run^[middle] (shiftPC front.length u) = shiftPC front.length q := by
    have placed := frameHandlerImported_relocateBranch_liveRun front (pieceDirectoryCode false) tail u middle alive
    rw [placement] at placed
    exact placed
  have qPos : q.pc = 13 := pos
  have fetch14 : code[base+14]? = some (.natConst 8 0) := (fetch 14).trans rfl
  have fetch15 : code[base+15]? = some (.natAdd 1 26 8) := (fetch 15).trans rfl
  let regs := Function.update (Function.update q.nr 8 0) 1 (q.nr 26)
  have choose : run^[2] (shiftPC front.length q) = {q with pc := base+16,nr := regs} := by
    have qLive : q.halted = false := alive
    simp [run,arithmeticStep,Function.iterate_succ_apply',shiftPC,frontLen,qPos,qLive,fetch14,fetch15,regs,Nat.add_assoc]
  have lookupAddress : q.nr 4 = pieceContextAddress s (s.nr 27) := by
    have address : q.nr 4 = pieceDirectoryAddress u (u.nr 27) := addressAt
    rw [address]
    rfl
  have chosen : q.nr 26 = s.nm (pieceContextAddress s (s.nr 27)) := by
    have vertex : q.nr 26 = u.nm (pieceDirectoryAddress u (u.nr 27)) := value
    rw [vertex]
    rfl
  dsimp only
  change let t := run^[4*s.nr 2+13] s; _
  dsimp only
  rw [show 4*s.nr 2+13 = 2+(middle+1) by dsimp [middle]; omega,Function.iterate_add_apply run 2,
    Function.iterate_add_apply run middle,Function.iterate_one,first,lookup,choose]
  refine ⟨rfl,alive,?_,?_,?_,nat,real,realRegs,?_,?_⟩
  · exact (show regs 4 = q.nr 4 from rfl).trans lookupAddress
  · exact (show regs 26 = q.nr 26 from rfl).trans chosen
  · exact (show regs 1 = q.nr 26 from rfl).trans chosen
  · exact bits
  · intro j high safe₁ safe₂
    have qKeep : q.nr j = u.nr j := keep j high safe₁
    change regs j = s.nr j
    simp only [regs,Function.update_of_ne (by omega : j ≠ 1),Function.update_of_ne (by omega : j ≠ 8),qKeep,
      u,Function.update_of_ne safe₂]

private theorem frameHandlerChecked_schedulerSelectPiece_online (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerSelectPiece pre.length ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := pieceContextAddress s.machine (s.machine.nr 27)
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+16 ∧ t.machine.halted = false ∧ t.machine.nr 4 = address ∧
      t.machine.nr 26 = s.machine.nm address ∧ t.machine.nr 1 = s.machine.nm address ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      (∀ j, 8 < j → j ≠ 26 → j ≠ 27 → t.machine.nr j = s.machine.nr j) := by
  subst P
  have code : schedulerSelectPiece pre.length = (selectPieceCore pre.length).map .core := by
    simp [schedulerSelectPiece,selectPieceCore,coreAt,List.append_assoc,List.map_map,Function.comp_def]
  rw [code]
  obtain ⟨target,alive,addr,key,slot,nat,real,reals,bits,keep⟩ := selectPieceCore_correct pre.length s.machine pc live
  dsimp only
  rw [frameHandlerImported_schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running alive]
  exact ⟨rfl,target,alive,addr,key,slot,nat,real,reals,bits,keep⟩

private theorem frameHandlerChecked_schedulerRetireHead_online (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let link := s.machine.nr 45+s.machine.nr 41
    let first := s.machine.nm link
    let pc' := if first ≤ s.machine.nr 45 then pre.length+81 else pre.length+3
    let regs := Function.update (Function.update s.machine.nr 46 link) 44 first
    let t := (onlineStep P n m 0 T ε G false S ω)^[3] s
    t = {s with machine := {s.machine with pc := pc',nr := regs},work := s.work+3} := by
  subst P
  let base := pre.length
  let block := retireHeadTest base
  let endCode := (eraseLedgerOutputCode (base+3)).map OnlineInstruction.core ++ [.core (.jump base)] ++
    schedulerContinueFrameCode dispatch ++ post
  have shape : pre ++ schedulerRetireLoopCode base dispatch ++ post = pre ++ block.map .core ++ endCode := by
    simp only [schedulerRetireLoopCode,block,endCode,List.append_assoc]
  let pad := List.replicate base ArithmeticInstruction.halt
  let code := pad++block
  have fetch (i : ℕ) : code[base+i]? = block[i]? := by
    rw [List.getElem?_append_right (by simp [pad]),List.length_replicate,Nat.add_sub_cancel_left]
  have first : code[base]? = some (.natAdd 46 45 41) := by simpa using (fetch 0).trans (by rfl)
  have second : code[base+1]? = some (.natLoad 44 46) := (fetch 1).trans rfl
  have branch : code[base+2]? = some (.natBranch 44 45 (base+81) (base+3)) := (fetch 2).trans rfl
  let link := s.machine.nr 45+s.machine.nr 41
  let node := s.machine.nm link
  let regs := Function.update (Function.update s.machine.nr 46 link) 44 node
  let next := if node ≤ s.machine.nr 45 then base+81 else base+3
  have read : (arithmeticStep code)^[3] s.machine = {s.machine with pc := next,nr := regs} := by
    simp only [Function.iterate_succ_apply',Function.iterate_zero,Function.id_def]
    simp [arithmeticStep,pc,live,first,second,branch,link,node,regs,next,base,Nat.add_assoc]
  dsimp only
  rw [shape,frameHandlerImported_schedulerAbsoluteCore_run pre endCode block n m T ε G S ω s 3 running (by rw [read]; exact live),read]

private theorem frameHandlerChecked_schedulerContinueFrame_online (pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let P := pre ++ schedulerContinueFrameCode dispatch ++ post
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := dispatch,nr := Function.update s.machine.nr 1 1},work := s.work+2} := by
  let block : List ArithmeticInstruction := [.natConst 1 1,.jump dispatch]
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  let code := pad++block
  have fetch (i : ℕ) : code[pre.length+i]? = block[i]? := by
    rw [List.getElem?_append_right (by simp [pad]),List.length_replicate,Nat.add_sub_cancel_left]
  have setRoot : code[pre.length]? = some (.natConst 1 1) := by simpa using (fetch 0).trans (by rfl)
  have jump : code[pre.length+1]? = some (.jump dispatch) := (fetch 1).trans rfl
  have resumed : (arithmeticStep code)^[2] s.machine =
      {s.machine with pc := dispatch,nr := Function.update s.machine.nr 1 1} := by
    simp [Function.iterate_succ_apply',arithmeticStep,setRoot,jump,pc,live]
  have runningCore : ((arithmeticStep code)^[2] s.machine).halted = false := by rw [resumed]; exact live
  exact (frameHandlerImported_schedulerAbsoluteCore_run pre post block n m T ε G S ω s 2 running runningCore).trans
    (congrArg (fun q : ArithmeticState => {s with machine := q,work := s.work+2}) resumed)

private theorem frameHandlerChecked_schedulerResume_online (P pre post : OnlineProgram) (before after : List ℕ) (target n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (resumeDispatchCode pre.length (before++target::after)).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (saved : s.machine.nr 54 = target) (smaller : ∀ address ∈ before, address < target) :
    let ticks := 2*before.length+3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j ≠ 55, t.machine.nr j = s.machine.nr j) := by
  subst P
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  have length : pad.length = pre.length := List.length_replicate
  have arrived := frameHandlerChecked_resumeDispatchCode_correct pad before after target s.machine (pc.trans length.symm) live saved smaller
  dsimp only at arrived ⊢
  rw [length] at arrived
  obtain ⟨target',alive,nat,real,reals,keep⟩ := arrived
  rw [frameHandlerImported_schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running alive]
  exact ⟨rfl,target',alive,nat,real,reals,keep⟩

private theorem frameHandlerChecked_schedulerMount_online (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ (schedulerMountCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stored : StoredChild regs s.machine child) (supported : RegistersSupported regs (activeChildState s.machine 0)) :
    let ticks := 24+regs.length*(4*s.machine.nr 2+11)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+24+14*regs.length ∧ t.machine.halted = false ∧ activeChildState t.machine child.pc = child ∧
    (∀ j : Fin 9, t.machine.nr (childMetadataRegisters[j.val]'j.isLt) = s.machine.nm (metadataHead s.machine+j.val)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62 := by
  subst P
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  have length : pad.length = pre.length := List.length_replicate
  have mounted := frameHandlerImported_schedulerMount_correct pad [] regs s.machine child (pc.trans length.symm) live stored supported
  dsimp only at mounted ⊢
  rw [length,List.append_nil] at mounted
  obtain ⟨target,stillLive,view,metadata,nat,real,keep,strength⟩ := mounted
  rw [frameHandlerImported_schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running stillLive]
  exact ⟨rfl,target,stillLive,view,metadata,nat,real,keep,strength⟩


private theorem frameHandlerChecked_schedulerPark_online (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T childPC : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (schedulerParkCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56) :
    let ticks := regs.length*(4*s.machine.nr 2+11)+24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+14*regs.length+24 ∧ t.machine.halted = false ∧
    StoredChild regs t.machine (activeChildState s.machine childPC) ∧
    (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) = s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j → t.machine.nr j = s.machine.nr j) ∧
    (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ i, 0 < s.machine.nr 1 → (∀ k, i ≠ 8*k+5) →
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i) ∧
    (∀ i, 0 < s.machine.nr 1 →
      let a := ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i
      a < s.machine.nr 40 → t.machine.nm a = s.machine.nm a) ∧
    (∀ ctx < 2^s.machine.nr 2, ctx ≠ s.machine.nr 1 → 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) := by
  subst P
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  have length : pad.length = pre.length := List.length_replicate
  have parked := frameHandlerImported_schedulerPark_correct pad [] regs s.machine childPC (pc.trans length.symm) live fits supported room
  dsimp only at parked ⊢
  rw [length,List.append_nil] at parked
  obtain ⟨target,alive,stored,metadata,keep,lo,hi,log,others,_⟩ := parked
  rw [frameHandlerImported_schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running alive]
  exact ⟨rfl,target,alive,stored,metadata,keep,lo,hi,by simpa [ledgerLogAddress,Nat.add_assoc] using log,others⟩

private theorem frameHandlerChecked_schedulerDeletionInput_online (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre childDeletionCode post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    {cn cm : ℕ} {η : ℝ} {birth : Graph} {message : EncodedUpdate}
    (input : ChildInputArrays s.machine cn cm η birth message)
    (separate : s.machine.nr 17+s.machine.nr 21 ≤ s.machine.nr 19) (room : s.machine.nr 19+2 ≤ s.machine.nr 56) :
    let t := (onlineStep P n m 0 T ε G false S ω)^[6] s
    t = {s with machine := t.machine,work := s.work+6} ∧ t.machine.pc = pre.length+6 ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ i, i < s.machine.nr 19 ∨ s.machine.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.machine.nr j = s.machine.nr j) := by
  subst P
  let start := {s with machine := {s.machine with pc := 0}}
  have localInput : ChildInputArrays start.machine cn cm η birth message :=
    input.frameHandlers_preserve_input (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨arrays,target,stillLive,real,reals,nat,keep⟩ :=
    frameHandlerImported_childDeletionCode_correct start.machine rfl live localInput separate room
  have entered : {start with machine := shiftPC pre.length start.machine} = s := by
    change {s with machine := {s.machine with pc := pre.length+0}} = s
    rw [Nat.add_zero,← pc]
  have run := frameHandlerImported_embedCoreBlock_liveRun pre childDeletionCode post n m 0 T ε G false S ω start 6 running stillLive
  rw [entered] at run
  dsimp only
  rw [run]
  exact ⟨rfl,congrArg (pre.length+·) target,stillLive,
    arrays.frameHandlers_preserve_input (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl),real,reals,nat,keep⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private retireHeadTest from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

private theorem AdaptiveRefresh.Main.Reduction.scheduler_frame_handler_specifications :
  (∀ (leading : List ArithmeticInstruction) (before after : List ℕ)
    (target : ℕ) (s : ArithmeticState) (hp : s.pc = leading.length) (hh : s.halted = false)
    (hSaved : s.nr 54 = target) (hBefore : ∀ t ∈ before, t < target),
    let p := leading ++ resumeDispatchCode leading.length (before ++ target :: after)
    let u := (arithmeticStep p)^[2 * before.length + 3] s
    u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
      u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerSelectPiece pre.length ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := pieceContextAddress s.machine (s.machine.nr 27)
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+16 ∧ t.machine.halted = false ∧ t.machine.nr 4 = address ∧
      t.machine.nr 26 = s.machine.nm address ∧ t.machine.nr 1 = s.machine.nm address ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      (∀ j, 8 < j → j ≠ 26 → j ≠ 27 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let link := s.machine.nr 45+s.machine.nr 41
    let first := s.machine.nm link
    let pc' := if first ≤ s.machine.nr 45 then pre.length+81 else pre.length+3
    let regs := Function.update (Function.update s.machine.nr 46 link) 44 first
    let t := (onlineStep P n m 0 T ε G false S ω)^[3] s
    t = {s with machine := {s.machine with pc := pc',nr := regs},work := s.work+3}) ∧
  (∀ (pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ schedulerContinueFrameCode dispatch ++ post
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := dispatch,nr := Function.update s.machine.nr 1 1},work := s.work+2}) ∧
  (∀ (P pre post : OnlineProgram) (before after : List ℕ) (target n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (resumeDispatchCode pre.length (before++target::after)).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (saved : s.machine.nr 54 = target) (smaller : ∀ address ∈ before, address < target),
    let ticks := 2*before.length+3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j ≠ 55, t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ (schedulerMountCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stored : StoredChild regs s.machine child) (supported : RegistersSupported regs (activeChildState s.machine 0)),
    let ticks := 24+regs.length*(4*s.machine.nr 2+11)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+24+14*regs.length ∧ t.machine.halted = false ∧ activeChildState t.machine child.pc = child ∧
    (∀ j : Fin 9, t.machine.nr (childMetadataRegisters[j.val]'j.isLt) = s.machine.nm (metadataHead s.machine+j.val)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T childPC : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (schedulerParkCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56),
    let ticks := regs.length*(4*s.machine.nr 2+11)+24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+14*regs.length+24 ∧ t.machine.halted = false ∧
    StoredChild regs t.machine (activeChildState s.machine childPC) ∧
    (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) = s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j → t.machine.nr j = s.machine.nr j) ∧
    (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ i, 0 < s.machine.nr 1 → (∀ k, i ≠ 8*k+5) →
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i) ∧
    (∀ i, 0 < s.machine.nr 1 →
      let a := ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i
      a < s.machine.nr 40 → t.machine.nm a = s.machine.nm a) ∧
    (∀ ctx < 2^s.machine.nr 2, ctx ≠ s.machine.nr 1 → 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre childDeletionCode post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    {cn cm : ℕ} {η : ℝ} {birth : Graph} {message : EncodedUpdate}
    (input : ChildInputArrays s.machine cn cm η birth message)
    (separate : s.machine.nr 17+s.machine.nr 21 ≤ s.machine.nr 19) (room : s.machine.nr 19+2 ≤ s.machine.nr 56),
    let t := (onlineStep P n m 0 T ε G false S ω)^[6] s
    t = {s with machine := t.machine,work := s.work+6} ∧ t.machine.pc = pre.length+6 ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ i, i < s.machine.nr 19 ∨ s.machine.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.machine.nr j = s.machine.nr j)) :=
  ⟨@frameHandlerChecked_resumeDispatchCode_correct, @frameHandlerChecked_schedulerSelectPiece_online, @frameHandlerChecked_schedulerRetireHead_online, @frameHandlerChecked_schedulerContinueFrame_online, @frameHandlerChecked_schedulerResume_online, @frameHandlerChecked_schedulerMount_online, @frameHandlerChecked_schedulerPark_online, @frameHandlerChecked_schedulerDeletionInput_online⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private rememberRemaining replayRemoval replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable

private theorem administrative_work : (∀ {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}),
    t = {s with machine := t.machine,work := s.work+(b+a)}) :=
  scheduler_prepass_execution_specifications.1

private theorem schedulerCountedDispatch_online : (∀ (P pre post : OnlineProgram) (finish remove erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (rememberRemaining ++ schedulerEditDispatchCode (pre.length+2) finish remove erase birth).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) {kind : ℕ}
    (tagEq : e.id = kind) (tag : kind ≤ 2)
    (hasBirth : kind = 2 → ∃ dims, (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let ticks := (2+(if kind = 2 then 14 else 8)+(if kind = 0 then 4 else if kind = 1 then 6 else 10))+2
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = (if kind = 0 then remove else if kind = 1 then erase else birth) ∧
    t.machine.nr 50 = s.machine.nr 60 ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (kind < 2 → t.machine.nr 60 = s.machine.nr 60-1 ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)) ∧
    (∀ dims, (readOutput (activeChildState s.machine childPC))[i+1]? = some dims → kind = 2 →
      t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
      t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  scheduler_prepass_execution_specifications.2.2.1

private theorem schedulerSkipBirth_online : (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre skipBirthPayloadCode (.core (.jump again) :: post))
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.2.1

private theorem schedulerReplayGuard_online : (∀ (P pre post : OnlineProgram) (skip handler n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (replayIfSurvives pre.length skip handler).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2),
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27))
    let ticks := 4*s.machine.nr 2+18+(if mark = 0 then 2 else 3)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 50 then skip else handler) ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j) :=
  scheduler_frame_execution_specifications.2.2.1

private theorem decodeEdits_frame_head : (∀ {fuel : ℕ} {rows : Graph} {edit : PieceEdit} {rest : List PieceEdit}
    (decodes : decodeEdits (fuel+1) rows = some (edit::rest)),
    ∃ tag suffix : Graph,
      rows = tag ++ suffix ∧ decodeEdits fuel suffix = some rest ∧
      match edit with
      | .remove key => ∃ row, tag = [row] ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, tag = [row] ∧ row.id = 1 ∧ row.u = key ∧ row.v = edgeId
      | .create key parents edges =>
          ∃ row dims payload,
            tag = row::dims::payload ∧ row.id = 2 ∧ row.u = key ∧
              payload.length = dims.id+dims.u ∧ parents = (payload.take dims.id).map Edge.id ∧
              edges = ((payload.drop dims.id).take dims.u).map (fun e => {e with weight := 1})) :=
  scheduler_edit_dispatch_specifications.2.2.2.2.2.1

private theorem contextCell_add : (∀ (s : ArithmeticState) (i k : ℕ),
    physicalChildCell s (i+k) = physicalChildCell s i + k*(2*2^s.nr 2)) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem replayHeaders_readContextOutput_fields : (∀ (s : ArithmeticState) (pc i : ℕ) {edge : Edge}
    (h : (readOutput (activeChildState s pc))[i]? = some edge),
    s.nm (physicalChildCell s (3*i+1)) = edge.id ∧
      s.nm (physicalChildCell s (3*i+2)) = edge.u ∧
      s.nm (physicalChildCell s (3*i+3)) = edge.v ∧
      s.rm (physicalChildCell s i) = edge.weight) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem replayDecodedHead {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s : InteractionState}
    (ready : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s) :
    ∃ fuel, decodeEdits (fuel+1) (rows.drop (rows.length-frameRecordCount (edit::rest))) = some (edit::rest) := by
  obtain ⟨fuel,decodes⟩ := ready.decodes
  cases fuel with
  | zero =>
    cases eq : rows.drop (rows.length-frameRecordCount (edit::rest)) <;> simp [decodeEdits,eq] at decodes
  | succ fuel => exact ⟨fuel,decodes⟩

private theorem SchedulerBirthPayload.of_decoded_frame (s : ArithmeticState) (childPC fuel i key : ℕ)
    (rows : Graph) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit)
    (decoded : decodeEdits (fuel+1) (rows.drop i) = some (.create key parents edges::rest))
    (buffer : readOutput (activeChildState s childPC) = rows)
    (cursor : s.nr 28 = physicalChildCell s (3*(i+2)+1)) (stride : s.nr 12 = 2*2^s.nr 2)
    (labels : s.nr 10 = parents.length) (count : s.nr 11 = edges.length)
    (room : s.nr 58+childInputCells parents.length edges.length ≤ s.nr 56) : SchedulerBirthPayload s parents edges := by
  obtain ⟨tag,suffix,raw,_,fields⟩ := decodeEdits_frame_head decoded
  obtain ⟨head,dims,data,rfl,_,_,total,labelsRows,edgeRows⟩ := fields
  have labelsLen : parents.length = dims.id := by
    rw [labelsRows,List.length_map,List.length_take,total,Nat.min_eq_left (by omega)]
  have edgesLen : edges.length = dims.u := by
    rw [edgeRows,List.length_map,List.length_take,List.length_drop,total]
    simp
  have rawAt (j : ℕ) (inside : j < data.length) :
      (readOutput (activeChildState s childPC))[i+2+j]? = some data[j] := by
    have read : (rows.drop i)[2+j]? = some data[j] := by
      rw [raw,show 2+j = j+2 by omega]
      change (data++suffix)[j]? = _
      rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside]
    rw [buffer]
    simpa only [List.getElem?_drop,Nat.add_assoc] using read
  have address (j k : ℕ) : physicalChildCell s (3*(i+2+j)+1+k) = s.nr 28+s.nr 12*(3*j+k) := by
    rw [show 3*(i+2+j)+1+k = (3*(i+2)+1)+(3*j+k) by omega,contextCell_add s _ _,← cursor,← stride]
    ring
  have source : s.nr 56 ≤ s.nr 28 := by
    rw [cursor]
    simp only [physicalChildCell,contextAddress]
    have lower := Nat.le_mul_of_pos_right (s.nr 56+childDataCell (3*(i+2)+1))
      (show 0 < 2^s.nr 2 by positivity)
    omega
  have unit : UnweightedInput edges := by
    intro e member
    rw [edgeRows] at member
    obtain ⟨rawEdge,_,rfl⟩ := List.mem_map.mp member
    rfl
  refine ⟨labels,count,room,source,unit,?_,?_⟩
  · intro j
    have part : j.val < dims.id := labelsLen ▸ j.isLt
    have inside : j.val < data.length := by rw [total]; omega
    have got := (replayHeaders_readContextOutput_fields s childPC (i+2+j.val) (rawAt j.val inside)).1
    have fieldAt : parents[j.val]? = some (data[j.val]'inside).id := by
      have lookup := congrArg (fun xs : List ℕ => xs[j.val]?) labelsRows
      rw [lookup,List.getElem?_map,List.getElem?_take,if_pos part,List.getElem?_eq_getElem inside] <;> rfl
    have value : parents[j] = (data[j.val]'inside).id := Option.some.inj
      ((List.getElem?_eq_getElem j.isLt).symm.trans fieldAt)
    have addr : physicalChildCell s (3*(i+2+j.val)+1) = s.nr 28+(3*s.nr 12)*j.val := by
      calc
        _ = s.nr 28+s.nr 12*(3*j.val) := by simpa only [Nat.add_zero] using address j.val 0
        _ = _ := by ring
    exact addr ▸ (got.trans value.symm)
  · intro j
    have part : j.val < dims.u := edgesLen ▸ j.isLt
    have inside : dims.id+j.val < data.length := by rw [total]; omega
    let e := data[dims.id+j.val]'inside
    have fieldAt : edges[j.val]? = some {e with weight := 1} := by
      have lookup := congrArg (fun xs : Graph => xs[j.val]?) edgeRows
      rw [lookup,List.getElem?_map,List.getElem?_take,if_pos part,List.getElem?_drop,
        List.getElem?_eq_getElem inside] <;> rfl
    have value : edges[j] = {e with weight := 1} := Option.some.inj
      ((List.getElem?_eq_getElem j.isLt).symm.trans fieldAt)
    obtain ⟨idAt,fromAt,toAt,_⟩ := replayHeaders_readContextOutput_fields s childPC (i+2+(dims.id+j.val))
      (rawAt (dims.id+j.val) inside)
    rw [value]
    have addr (k : ℕ) : physicalChildCell s (3*(i+2+(dims.id+j.val))+1+k) =
        s.nr 28+(3*s.nr 12)*parents.length+s.nr 12*(3*j.val+k) := by
      rw [address,labelsLen]
      ring
    change s.nm (s.nr 28+(3*s.nr 12)*parents.length+s.nr 12*(3*j.val)) = e.id ∧ _
    refine ⟨?_,?_,?_⟩
    · simpa only [Nat.add_zero,addr 0] using idAt
    · simpa only [show 3*(i+2+(dims.id+j.val))+2 = 3*(i+2+(dims.id+j.val))+1+1 by omega,addr 1] using fromAt
    · simpa only [show 3*(i+2+(dims.id+j.val))+3 = 3*(i+2+(dims.id+j.val))+1+2 by omega,addr 2] using toAt

private theorem schedulerReplay_birth_blocks (pre post : OnlineProgram) (publish erase birth : ℕ) :
    let base := pre.length
    let P := pre ++ (schedulerFrameReplayCode base publish erase birth).map .core ++ post
    ∃ check skip : OnlineProgram,
      check.length = base+98 ∧ skip.length = base+122 ∧
      P = check ++ (replayIfSurvives check.length (base+122) birth).map .core ++
        (skipBirthPayloadCode.map (relocateBranch (base+122))).map .core ++ [.core (.jump base)] ++ post ∧
      P = embedCoreBlock skip skipBirthPayloadCode (.core (.jump base)::post) := by
  let base := pre.length
  let before := rememberRemaining ++ schedulerEditDispatchCode (base+2) publish (base+28) (base+74) (base+98) ++
    replayRemoval (base+28) base ++ replayIfSurvives (base+74) base erase
  let guard := replayIfSurvives (base+98) (base+122) birth
  let check := pre ++ before.map OnlineInstruction.core
  let skip := pre ++ (before++guard).map OnlineInstruction.core
  have checkLen : check.length = base+98 := by
    rw [show check.length = base+before.length by simp only [check,base,List.length_append,List.length_map]]
    rfl
  have skipLen : skip.length = base+122 := by
    rw [show skip.length = base+(before++guard).length by simp only [skip,base,List.length_append,List.length_map]]
    rfl
  refine ⟨check,skip,checkLen,skipLen,?_,?_⟩
  · rw [checkLen]
    simp only [schedulerFrameReplayCode,check,before,base,Nat.add_assoc,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc] <;> rfl
  · unfold embedCoreBlock
    rw [skipLen]
    simp only [schedulerFrameReplayCode,skip,before,guard,base,Nat.add_assoc,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append,List.map_map,Function.comp_def] <;> rfl

private theorem schedulerReplay_birthSkip_online (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length+122) (live : s.machine.halted = false) (running : s.done = false) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧
    t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j) := by
  obtain ⟨_,skip,_,skipLen,_,placement⟩ := schedulerReplay_birth_blocks pre post publish erase birth
  exact schedulerSkipBirth_online _ skip post pre.length n m T ε G S ω s placement
    (pc.trans skipLen.symm) live running

private theorem schedulerReplay_birthGuard_online (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length+98) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27))
    let ticks := 4*s.machine.nr 2+18+(if mark = 0 then 2 else 3)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 50 then pre.length+122 else birth) ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j) := by
  let base := pre.length
  let postGuard := (skipBirthPayloadCode.map (relocateBranch (base+122))).map OnlineInstruction.core ++
    [.core (.jump base)] ++ post
  let P := pre ++ (schedulerFrameReplayCode base publish erase birth).map .core ++ post
  obtain ⟨check,_,checkLen,_,placement,_⟩ := schedulerReplay_birth_blocks pre post publish erase birth
  have layout : P = check ++ (replayIfSurvives check.length (base+122) birth).map .core ++ postGuard := by
    simpa only [P,base,postGuard,List.append_assoc] using placement
  exact schedulerReplayGuard_online P check postGuard (base+122) birth n m T ε G S ω s layout
    (pc.trans checkLen.symm) live running stride

private theorem schedulerReplay_birthHeader_online (pre post : OnlineProgram) (publish erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e dims : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 2)
    (dimensions : (readOutput (activeChildState s.machine childPC))[i+1]? = some dims) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u)
    let ticks := (4*s.machine.nr 2+18+(if mark = 0 then 2 else 3))+28
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 60 then pre.length+122 else birth) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
    t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1) ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 12 = s.machine.nr 12 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let base := pre.length
  let parser := rememberRemaining ++ schedulerEditDispatchCode (base+2) publish (base+28) (base+74) (base+98)
  let tail := replayRemoval (base+28) base ++ replayIfSurvives (base+74) base erase ++
    replayIfSurvives (base+98) (base+122) birth ++ skipBirthPayloadCode.map (relocateBranch (base+122)) ++ [.jump base]
  let P := pre ++ (schedulerFrameReplayCode base publish erase birth).map .core ++ post
  let run := onlineStep P n m 0 T ε G false S ω
  have layout : P = pre ++ parser.map .core ++ (tail.map .core++post) := by
    simp only [P,parser,tail,schedulerFrameReplayCode,Nat.add_assoc,List.map_append,List.append_assoc]
  have parsed := schedulerCountedDispatch_online P pre (tail.map .core++post) publish (base+28) (base+74) (base+98)
    childPC i n m T ε G S ω s layout pc live running more cursor stride row tag (by decide) (fun _ => ⟨dims,dimensions⟩)
  dsimp only at parsed
  let u := run^[28] s
  obtain ⟨state,alive,atGuard,rank,key,_,nat,real,_,payload,controls⟩ := parsed
  obtain ⟨labels,edges,left,atPayload⟩ := payload dims dimensions rfl
  have uKey : u.machine.nr 27 = e.u := key
  have uRank : u.machine.nr 50 = s.machine.nr 60 := rank
  have uNat : u.machine.nm = s.machine.nm := nat
  have uBits : u.machine.nr 2 = s.machine.nr 2 := controls 2 (by decide)
  have uFloor : u.machine.nr 56 = s.machine.nr 56 := controls 56 (by decide)
  have uStepSize : u.machine.nr 12 = s.machine.nr 12 := controls 12 (by decide)
  have uRunning : u.done = false := (congrArg InteractionState.done state).trans running
  have uStride : u.machine.nr 12 = 2*2^u.machine.nr 2 := by rw [uStepSize,uBits,stride]
  have guarded := schedulerReplay_birthGuard_online pre post publish erase birth n m T ε G S ω u
    atGuard alive uRunning uStride
  dsimp only at guarded
  have uMark : u.machine.nm (frameRemovalAddress (u.machine.nr 2) (u.machine.nr 56) (u.machine.nr 27)) =
      s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u) := by rw [uNat,uBits,uFloor,uKey]
  rw [uMark,uRank,uBits] at guarded
  let ticks := 4*s.machine.nr 2+18+(if s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u) = 0
    then 2 else 3)
  let t := run^[ticks] u
  obtain ⟨status,arrived,stillLive,nat',real',_,keep⟩ := guarded
  change let result := run^[ticks+28] s; _
  dsimp only
  rw [Function.iterate_add_apply run ticks 28]
  have saved (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 8 < j) (safe : j ≠ 26) : t.machine.nr j = u.machine.nr j := keep j h safe
  refine ⟨administrative_work (a := 28) (b := ticks) state status,arrived,stillLive,
    (saved 27 (by decide) (by decide)).trans uKey,(saved 10 (by decide) (by decide)).trans labels,
    (saved 11 (by decide) (by decide)).trans edges,(saved 60 (by decide) (by decide)).trans left,
    (saved 28 (by decide) (by decide)).trans atPayload,nat'.trans nat,real'.trans real,
    (saved 1 (by decide) (by decide)).trans (controls 1 (by decide)),(saved 2 (by decide) (by decide)).trans uBits,
    (saved 12 (by decide) (by decide)).trans uStepSize,(saved 56 (by decide) (by decide)).trans uFloor,?_⟩
  intro j safe
  have h : (j = 1 ∨ j = 2 ∨ 8 < j) ∧ j ≠ 26 ∧ j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
    rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (saved j h.1 h.2.1).trans (controls j h.2.2)

private theorem schedulerReplay_eraseHeader_online (pre post : OnlineProgram) (publish erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 1) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u)
    let ticks := (4*s.machine.nr 2+18+(if mark = 0 then 2 else 3))+18
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 60 then pre.length else erase) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let base := pre.length
  let parser := rememberRemaining ++ schedulerEditDispatchCode (base+2) publish (base+28) (base+74) (base+98)
  let remove := replayRemoval (base+28) base
  let guard := replayIfSurvives (base+74) base erase
  let suffix := (replayIfSurvives (base+98) (base+122) birth ++
    skipBirthPayloadCode.map (relocateBranch (base+122)) ++ [ArithmeticInstruction.jump base]).map OnlineInstruction.core ++ post
  let front := pre ++ parser.map OnlineInstruction.core ++ remove.map OnlineInstruction.core
  let P := pre ++ (schedulerFrameReplayCode base publish erase birth).map .core ++ post
  let run := onlineStep P n m 0 T ε G false S ω
  have length : front.length = base+74 := by
    have sum : parser.length+remove.length = 74 := rfl
    simpa [front,base,List.length_append,Nat.add_assoc] using congrArg (pre.length+·) sum
  have layout : P = front ++ guard.map .core ++ suffix := by
    simp only [P,front,parser,remove,guard,suffix,schedulerFrameReplayCode,Nat.add_assoc,Nat.reduceAdd,
      List.map_append,List.append_assoc]
  have parserLayout : P = pre ++ parser.map .core ++ (remove.map .core++guard.map .core++suffix) := by
    simpa only [front,List.append_assoc] using layout
  obtain ⟨uState,uLive,uPC,uRank,uKey,uId,uNat,uReal,small,_,controls⟩ :=
    schedulerCountedDispatch_online P pre (remove.map .core++guard.map .core++suffix)
      publish (base+28) (base+74) (base+98) childPC i n m T ε G S ω s parserLayout pc live running
      more cursor stride row tag (by decide) (by intro impossible; cases impossible)
  let u := run^[18] s
  obtain ⟨uCount,uCursor⟩ := small (by decide)
  have guardLayout : P = front ++ (replayIfSurvives front.length base erase).map .core ++ suffix := by
    rw [length]
    exact layout
  have uBits : u.machine.nr 2 = s.machine.nr 2 := controls 2 (by decide)
  have uFloor : u.machine.nr 56 = s.machine.nr 56 := controls 56 (by decide)
  have uStride : u.machine.nr 12 = 2*2^u.machine.nr 2 := by
    have same : u.machine.nr 12 = s.machine.nr 12 := controls 12 (by decide)
    rw [same,uBits,stride]
  have uMark : u.machine.nm (frameRemovalAddress (u.machine.nr 2) (u.machine.nr 56) (u.machine.nr 27)) =
      s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u) := by
    rw [uBits,uFloor,show u.machine.nr 27 = e.u from uKey,show u.machine.nm = s.machine.nm from uNat]
  have executed := schedulerReplayGuard_online P front suffix base erase n m T ε G S ω u guardLayout
    ((show u.machine.pc = base+74 from uPC).trans length.symm) uLive
    ((congrArg InteractionState.done uState).trans running) uStride
  dsimp only at executed
  rw [uMark,show u.machine.nr 50 = _ from uRank,uBits] at executed
  obtain ⟨status,arrived,alive,nat,real,_,keep⟩ := executed
  dsimp only
  rw [Function.iterate_add_apply run]
  refine ⟨administrative_work uState status,arrived,alive,
    (keep 27 (by decide) (by decide)).trans uKey,(keep 15 (by decide) (by decide)).trans uId,
    (keep 60 (by decide) (by decide)).trans uCount,(keep 28 (by decide) (by decide)).trans uCursor,
    nat.trans uNat,real.trans uReal,?_⟩
  intro j saved
  have bounds : (j = 1 ∨ j = 2 ∨ 8 < j) ∧ j ≠ 26 ∧ j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
    rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (keep j bounds.1 bounds.2.1).trans (controls j bounds.2.2)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_replay_header_specifications :
  (∀ {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s : InteractionState}
    (ready : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s),
    ∃ fuel, decodeEdits (fuel+1) (rows.drop (rows.length-frameRecordCount (edit::rest))) = some (edit::rest)) ∧
  (∀ (s : ArithmeticState) (childPC fuel i key : ℕ)
    (rows : Graph) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit)
    (decoded : decodeEdits (fuel+1) (rows.drop i) = some (.create key parents edges::rest))
    (buffer : readOutput (activeChildState s childPC) = rows)
    (cursor : s.nr 28 = physicalChildCell s (3*(i+2)+1)) (stride : s.nr 12 = 2*2^s.nr 2)
    (labels : s.nr 10 = parents.length) (count : s.nr 11 = edges.length)
    (room : s.nr 58+childInputCells parents.length edges.length ≤ s.nr 56),
    SchedulerBirthPayload s parents edges) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length+122) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧
    t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length+98) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27))
    let ticks := 4*s.machine.nr 2+18+(if mark = 0 then 2 else 3)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 50 then pre.length+122 else birth) ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e dims : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 2)
    (dimensions : (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u)
    let ticks := (4*s.machine.nr 2+18+(if mark = 0 then 2 else 3))+28
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 60 then pre.length+122 else birth) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
    t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1) ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 12 = s.machine.nr 12 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 1),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u)
    let ticks := (4*s.machine.nr 2+18+(if mark = 0 then 2 else 3))+18
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 60 then pre.length else erase) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  ⟨@replayDecodedHead, @SchedulerBirthPayload.of_decoded_frame, @schedulerReplay_birthSkip_online, @schedulerReplay_birthGuard_online, @schedulerReplay_birthHeader_online, @schedulerReplay_eraseHeader_online⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private contractedRow from Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

private theorem ledgerEdit_outputVisible : (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s),
    (readOutput s).Perm
      (batches.flatMap fun b => contractPiece b.checkpoint (readOutput (live.paused b.start.key).machine))) :=
  scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ledgerEdit_checkpointGuarantees : (∀ {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η A : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (hSize : sizeBudget B p.parent.length v.capacity η ≤ A*p.parent.length),
    ReweightedSubgraph p.parent.length p.live H ∧
    opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤
      η*initialMaxDegree p.parent.length p.birth ∧
      (H.length : ℝ) ≤ A*p.parent.length) :=
  scheduler_child_checkpoint_specifications.2.2.2.2.2.2.1

private noncomputable def updatedLedgerErasure {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (selected : PieceBatch) (member : selected ∈ batches) (id : ℕ)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (resolved : nextRows = Function.update live.rows (live.slot selected.start.key)
      (fun i => (readOutput child.machine)[i]?.bind (contractedRow selected.checkpoint)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = live.slot k)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (delivered : child.G = (eraseFromPiece selected.checkpoint id).live)
    (stored : StoredChild regs (atContext t (live.slot selected.start.key)) child.machine)
    (otherStored : ∀ b ∈ batches, b.start.key ≠ selected.start.key →
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (live.slot selected.start.key))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, b.start.key ≠ selected.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)) :
    SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge selected.start.key id)) t := by
  let key := selected.start.key
  let edit (b : PieceBatch) := if b.start.key = key then {b with erasedRev := id::b.erasedRev} else b
  let paused := Function.update live.paused key child
  let buffers := Function.update live.buffers key buffer
  have sameKey (b : PieceBatch) : (edit b).start.key = b.start.key := by dsimp [edit]; split <;> rfl
  have selected_at (b : PieceBatch) (hb : b ∈ batches) (same : b.start.key = key) : b = selected :=
    List.inj_on_of_nodup_map live.keys hb member same
  have differentSlot (b : PieceBatch) (hb : b ∈ batches) (other : b.start.key ≠ key) :
      live.slot b.start.key ≠ live.slot key := by
    intro eq
    exact other (congrArg (fun b : PieceBatch => b.start.key) (List.inj_on_of_nodup_map live.slots hb member eq))
  change SchedulerLiveLedger regs (batches.map edit) t
  refine {
    slot := live.slot
    paused := paused
    buffers := fun k => {buffers k with nm := t.nm,rm := t.rm,nr := Function.update (buffers k).nr 56 (t.nr 56)}
    rows := nextRows
    nodes := nextNodes
    directory := directory
    keys := by simpa [List.map_map,Function.comp_def,sameKey] using live.keys
    slots := by simpa [List.map_map,Function.comp_def,sameKey] using live.slots
    absent := ?_
    allocated := ?_
    nextFits := by rw [next,bits]; exact live.nextFits
    children := ?_
    metadata := ?_
    bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
    graph := ?_
    projected := ?_
    inactive := ?_
    ledger := ledger }
  · intro k cannot
    exact live.absent k (fun b hb => by simpa [sameKey] using cannot (edit b) (List.mem_map_of_mem hb))
  · intro b hb
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    simpa only [sameKey,next] using live.allocated before beforeMem
  · intro b hb
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    rw [sameKey]
    by_cases h : before.start.key = key
    · simpa [paused,h,key] using stored
    · simpa [paused,Function.update_of_ne h] using otherStored before beforeMem h
  · intro b hb j
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    have protect : childMetadataRegisters[j.val]'j.isLt ≠ 56 := by fin_cases j <;> decide
    rw [sameKey]
    by_cases h : before.start.key = key
    · simpa [buffers,h,key,Function.update_of_ne protect] using metadata j
    · simpa [buffers,Function.update_of_ne h,Function.update_of_ne protect] using otherMetadata before beforeMem h j
  · intro b hb
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    rw [sameKey]
    by_cases h : before.start.key = key
    · have same := selected_at before beforeMem h
      subst before
      simpa [paused,edit,key,PieceBatch.checkpoint] using delivered
    · simpa [paused,edit,h,Function.update_of_ne h] using live.graph before beforeMem
  · intro b hb i
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    rw [sameKey,resolved]
    by_cases h : before.start.key = key
    · have same := selected_at before beforeMem h
      subst before
      simp [paused,edit,key,PieceBatch.checkpoint,contractedRow,eraseFromPiece] <;> rfl
    · have different : live.slot before.start.key ≠ live.slot selected.start.key := differentSlot before beforeMem h
      rw [Function.update_of_ne different]
      simpa [paused,edit,h,Function.update_of_ne h] using live.projected before beforeMem i
  · intro ctx absent i
    have cannot : ∀ b ∈ batches, live.slot b.start.key ≠ ctx := by
      intro b hb
      simpa only [sameKey] using absent (edit b) (List.mem_map_of_mem hb)
    simpa [resolved,Function.update_of_ne (cannot selected member).symm] using live.inactive ctx cannot i

private noncomputable def updatedLedgerBirth {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (key : ℕ) (parents : List ℕ) (edges : Graph)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (fresh : ∀ b ∈ batches, b.start.key ≠ key)
    (resolved : nextRows = Function.update live.rows (s.nr 59)
      (fun i => (readOutput child.machine)[i]?.bind (projectLedgerEdge parents)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = Function.update live.slot key (s.nr 59) k)
    (next : t.nr 59 = s.nr 59+1) (room : t.nr 59 ≤ 2^t.nr 2) (positive : 2 ≤ s.nr 59)
    (delivered : child.G = edges)
    (stored : StoredChild regs (atContext t (s.nr 59)) child.machine)
    (otherStored : ∀ b ∈ batches,
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (s.nr 59))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)) :
    SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t := by
  let born := initialPieceBatch (newPiece key parents edges)
  let slot := Function.update live.slot key (s.nr 59)
  let paused := Function.update live.paused key child
  let buffers := Function.update live.buffers key buffer
  have bornKey : born.start.key = key := rfl
  have bornCtx : slot born.start.key = s.nr 59 := by simp [bornKey,slot]
  have previous (b : PieceBatch) (hb : b ∈ batches) : slot b.start.key = live.slot b.start.key :=
    Function.update_of_ne (fresh b hb) _ _
  change SchedulerLiveLedger regs (born::batches) t
  refine {
    slot := slot
    paused := paused
    buffers := fun k => {buffers k with nm := t.nm,rm := t.rm,nr := Function.update (buffers k).nr 56 (t.nr 56)}
    rows := nextRows
    nodes := nextNodes
    directory := directory
    keys := ?_
    slots := ?_
    absent := ?_
    allocated := ?_
    nextFits := room
    children := ?_
    metadata := ?_
    bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
    graph := ?_
    projected := ?_
    inactive := ?_
    ledger := ledger }
  · simp only [List.map_cons,List.nodup_cons,bornKey]
    exact ⟨by rintro h; obtain ⟨b,hb,eq⟩ := List.mem_map.mp h; exact fresh b hb eq,live.keys⟩
  · simp only [List.map_cons,List.nodup_cons,bornCtx]
    rw [show (batches.map fun b => slot b.start.key) = (batches.map fun b => live.slot b.start.key) from
      List.map_congr_left previous]
    exact ⟨by rintro h; obtain ⟨b,hb,eq⟩ := List.mem_map.mp h; have := (live.allocated b hb).2; omega,live.slots⟩
  · intro k absent
    have ne : k ≠ key := fun same => absent born (by simp) (bornKey.trans same.symm)
    change Function.update live.slot key (s.nr 59) k = 0
    rw [Function.update_of_ne ne]
    exact live.absent k (fun b hb => absent b (List.mem_cons_of_mem _ hb))
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx,next]
      omega
    · rw [previous b hb,next]
      exact ⟨(live.allocated b hb).1,(live.allocated b hb).2.trans (by omega)⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx]
      simpa [bornKey,paused] using stored
    · simpa [previous b hb,paused,Function.update_of_ne (fresh b hb)] using otherStored b hb
  · intro b hb j
    have protect : childMetadataRegisters[j.val]'j.isLt ≠ 56 := by fin_cases j <;> decide
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx]
      simpa [bornKey,buffers,Function.update_of_ne protect] using metadata j
    · simpa [previous b hb,buffers,Function.update_of_ne protect,Function.update_of_ne (fresh b hb)] using otherMetadata b hb j
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simpa [born,bornKey,paused,initialPieceBatch,newPiece,PieceBatch.checkpoint] using delivered
    · simpa [paused,Function.update_of_ne (fresh b hb)] using live.graph b hb
  · intro b hb i
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx]
      simp [resolved,bornKey,paused,born,initialPieceBatch,newPiece,PieceBatch.checkpoint,contractedRow] <;> rfl
    · have different : live.slot b.start.key ≠ s.nr 59 := Nat.ne_of_lt (live.allocated b hb).2
      simpa [resolved,previous b hb,paused,Function.update_of_ne different,Function.update_of_ne (fresh b hb)] using
        live.projected b hb i
  · intro ctx absent i
    have newAway : ctx ≠ s.nr 59 := fun equal => absent born (by simp) (bornCtx.trans equal.symm)
    rw [resolved,Function.update_of_ne newAway]
    exact live.inactive ctx (fun b hb => by simpa [previous b hb] using absent b (List.mem_cons_of_mem _ hb)) i

private theorem ledgerEdit_preserveBank : (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (base : t.nr 56 = s.nr 56) (bits : t.nr 2 = s.nr 2)
    (nat : contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (real : contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx),
    StoredChild regs (atContext t ctx) q) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private noncomputable def updatedLedgerRetirement {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (removed : PieceBatch) (member : removed ∈ batches)
    (table : ∀ key, t.nm (pieceContextAddress t key) =
      if key = removed.start.key then 0 else live.slot key)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (images : ∀ ctx < 2^s.nr 2, 0 < ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i)
    (metadata : ∀ b ∈ batches, b.start.key ≠ removed.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot b.start.key))+j.val))
    (ledger : SchedulerLedgerContents t
      (Function.update live.rows (live.slot removed.start.key) (fun _ => none))
      (Function.update live.nodes (live.slot removed.start.key) [])) :
    SchedulerLiveLedger regs (advancePieceBatches batches (.remove removed.start.key)) t := by
  let key := removed.start.key
  let removedSlot := live.slot key
  let kept := advancePieceBatches batches (.remove key)
  let directory := Function.update live.slot key 0
  have keptAt (b : PieceBatch) : b ∈ kept ↔ b ∈ batches ∧ b.start.key ≠ key := by
    simp [kept,advancePieceBatches]
  have different (b : PieceBatch) (hb : b ∈ kept) : live.slot b.start.key ≠ removedSlot := by
    intro eq
    obtain ⟨inAll,other⟩ := (keptAt b).mp hb
    have same := List.inj_on_of_nodup_map live.slots inAll member eq
    exact other (congrArg (fun b : PieceBatch => b.start.key) same)
  have keptSlot (b : PieceBatch) (hb : b ∈ kept) : directory b.start.key = live.slot b.start.key :=
    Function.update_of_ne ((keptAt b).mp hb).2 _ _
  let activeRows := Function.update live.rows removedSlot (fun _ => none)
  refine {
    slot := directory
    paused := live.paused
    buffers := fun k => {live.buffers k with
      nm := t.nm
      rm := t.rm
      nr := Function.update (live.buffers k).nr 56 (t.nr 56)}
    rows := activeRows
    nodes := Function.update live.nodes removedSlot []
    directory := by intro k; simpa [directory,Function.update_apply] using table k
    keys := ?_
    slots := ?_
    absent := ?_
    allocated := ?_
    nextFits := by rw [bits,next]; exact live.nextFits
    children := ?_
    metadata := ?_
    bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
    graph := fun b hb => live.graph b ((keptAt b).mp hb).1
    projected := ?_
    inactive := ?_
    ledger := ledger }
  · exact (List.filter_sublist.map _).nodup live.keys
  · have equal : (kept.map fun b => directory b.start.key) = kept.map (fun b => live.slot b.start.key) :=
      List.map_congr_left keptSlot
    rw [equal]
    exact (List.filter_sublist.map _).nodup live.slots
  · intro k no
    by_cases same : k = key
    · simp [directory,same]
    · change Function.update live.slot key 0 k = 0
      rw [Function.update_of_ne same]
      apply live.absent k
      intro b hb eq
      exact no b ((keptAt b).mpr ⟨hb,fun hit => same (eq.symm.trans hit)⟩) eq
  · intro b hb
    rw [keptSlot b hb,next]
    exact live.allocated b ((keptAt b).mp hb).1
  · intro b hb
    rw [keptSlot b hb]
    have original := live.children b ((keptAt b).mp hb).1
    have bounds := live.allocated b ((keptAt b).mp hb).1
    have active (i : ℕ) := images (live.slot b.start.key) (bounds.2.trans_le live.nextFits) (by omega) i
    exact ledgerEdit_preserveBank original floor bits (funext fun i => (active i).1) (funext fun i => (active i).2)
  · intro b hb j
    rw [keptSlot b hb,metadata b ((keptAt b).mp hb).1 ((keptAt b).mp hb).2 j]
    have keep := live.metadata b ((keptAt b).mp hb).1 j
    have distinct : childMetadataRegisters[j.val]'j.isLt ≠ 56 := by fin_cases j <;> decide
    simpa [Function.update_of_ne distinct] using keep
  · intro b hb i
    rw [keptSlot b hb]
    simpa [activeRows,Function.update_of_ne (different b hb)] using live.projected b ((keptAt b).mp hb).1 i
  · intro ctx absent i
    by_cases same : ctx = removedSlot
    · simp [activeRows,same]
    · change Function.update live.rows removedSlot (fun _ => none) ctx i = none
      rw [Function.update_of_ne same]
      apply live.inactive ctx
      intro b hb atCtx
      have keyNe : b.start.key ≠ key := by
        intro eq
        exact same (atCtx.symm.trans (congrArg live.slot eq))
      have keptB := (keptAt b).mpr ⟨hb,keyNe⟩
      exact absent b keptB ((keptSlot b keptB).trans atCtx)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private contractedRow from Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

private theorem AdaptiveRefresh.Main.Reduction.scheduler_ledger_edit_specifications :
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (selected : PieceBatch) (member : selected ∈ batches) (id : ℕ)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (resolved : nextRows = Function.update live.rows (live.slot selected.start.key)
      (fun i => (readOutput child.machine)[i]?.bind (contractedRow selected.checkpoint)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = live.slot k)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (delivered : child.G = (eraseFromPiece selected.checkpoint id).live)
    (stored : StoredChild regs (atContext t (live.slot selected.start.key)) child.machine)
    (otherStored : ∀ b ∈ batches, b.start.key ≠ selected.start.key →
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (live.slot selected.start.key))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, b.start.key ≠ selected.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)),
    ∃ updated : SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge selected.start.key id)) t,
      updated.slot = live.slot ∧
      updated.paused = Function.update live.paused selected.start.key child ∧
      updated.rows = nextRows ∧ updated.nodes = nextNodes ∧
      updated.buffers = fun k =>
        let previous := Function.update live.buffers selected.start.key buffer k
        { previous with
          nm := t.nm
          rm := t.rm
          nr := Function.update previous.nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (key : ℕ) (parents : List ℕ) (edges : Graph)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (fresh : ∀ b ∈ batches, b.start.key ≠ key)
    (resolved : nextRows = Function.update live.rows (s.nr 59)
      (fun i => (readOutput child.machine)[i]?.bind (projectLedgerEdge parents)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = Function.update live.slot key (s.nr 59) k)
    (next : t.nr 59 = s.nr 59+1) (room : t.nr 59 ≤ 2^t.nr 2) (positive : 2 ≤ s.nr 59)
    (delivered : child.G = edges)
    (stored : StoredChild regs (atContext t (s.nr 59)) child.machine)
    (otherStored : ∀ b ∈ batches,
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (s.nr 59))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)),
    ∃ updated : SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t,
      updated.slot = Function.update live.slot key (s.nr 59) ∧
      updated.paused = Function.update live.paused key child ∧
      updated.rows = nextRows ∧ updated.nodes = nextNodes ∧
      updated.buffers = fun k =>
        let previous := Function.update live.buffers key buffer k
        { previous with
          nm := t.nm
          rm := t.rm
          nr := Function.update previous.nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (P : OnlineProgram) (B : ResourceBounds)
    (C φ ε A : ℝ) (n m maxBirth : ℕ) (frame : Snapshot)
    (visible : frame.H = readOutput s) (valid : ValidGraph n frame.G)
    (decomp : ValidDecomposition C φ n m frame.G (batches.map PieceBatch.checkpoint))
    (child : ∀ b ∈ batches, Nonempty (ChildCheckpoint P B maxBirth (ε*φ^5/(2*C^2)) b.checkpoint
      (readOutput (live.paused b.start.key).machine)))
    (uniformSize : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels),
    Nonempty (DenseFrameAssembly C φ ε A n m frame)) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (removed : PieceBatch) (member : removed ∈ batches)
    (table : ∀ key, t.nm (pieceContextAddress t key) =
      if key = removed.start.key then 0 else live.slot key)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (images : ∀ ctx < 2^s.nr 2, 0 < ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i)
    (metadata : ∀ b ∈ batches, b.start.key ≠ removed.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot b.start.key))+j.val))
    (ledger : SchedulerLedgerContents t
      (Function.update live.rows (live.slot removed.start.key) (fun _ => none))
      (Function.update live.nodes (live.slot removed.start.key) [])),
    ∃ updated : SchedulerLiveLedger regs (advancePieceBatches batches (.remove removed.start.key)) t,
      updated.slot = Function.update live.slot removed.start.key 0 ∧
      updated.paused = live.paused ∧
      updated.rows = Function.update live.rows (live.slot removed.start.key) (fun _ => none) ∧
      updated.nodes = Function.update live.nodes (live.slot removed.start.key) [] ∧
      updated.buffers = fun k =>
        { live.buffers k with
          nm := t.nm
          rm := t.rm
          nr := Function.update (live.buffers k).nr 56 (t.nr 56) }) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro regs batches s t live selected member id child buffer nextNodes nextRows resolved
      ledger directory bits floor next delivered stored otherStored metadata otherMetadata
    exact ⟨updatedLedgerErasure live selected member id child buffer nextNodes nextRows resolved
      ledger directory bits floor next delivered stored otherStored metadata otherMetadata,
      rfl, rfl, rfl, rfl, rfl⟩
  · intro regs batches s t live key parents edges child buffer nextNodes nextRows fresh resolved
      ledger directory next room positive delivered stored otherStored metadata otherMetadata
    exact ⟨updatedLedgerBirth live key parents edges child buffer nextNodes nextRows fresh resolved
      ledger directory next room positive delivered stored otherStored metadata otherMetadata,
      rfl, rfl, rfl, rfl, rfl⟩
  · intro regs batches s live P B C φ ε A n m maxBirth frame visible valid decomp child uniformSize
    refine ⟨⟨batches, (fun b => readOutput (live.paused b.start.key).machine),
      valid, decomp, visible.symm ▸ ledgerEdit_outputVisible live, ?_⟩⟩
    intro b hb
    obtain ⟨checkpoint⟩ := child b hb
    exact ledgerEdit_checkpointGuarantees checkpoint (uniformSize _ _ checkpoint.capacity_le)

  · intro regs batches s t live removed member table bits floor next images metadata ledger
    exact ⟨updatedLedgerRetirement live removed member table bits floor next images metadata ledger,
      rfl, rfl, rfl, rfl, rfl⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private wasRemoved isRemoval from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

private theorem frameRemoval_store_context : (∀ (s : ArithmeticState) (key value ctx : ℕ)
    (active : 0 < ctx) (fits : ctx < 2^s.nr 2),
    contextBankView (Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
      (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx) :=
  scheduler_frame_table_specifications.2.2.2.2.2.1

private theorem frameImported_ledgerAddress : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

private theorem SchedulerAdministrativeFrame.of_unchanged {s t : ArithmeticState}
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56) (allocation : t.nr 59 = s.nr 59)
    (metadata : t.nr 57 = s.nr 57) (logStride : t.nr 41 = s.nr 41) (tag : t.nr 63 = s.nr 63)
    (inputCursor : t.nr 58 = s.nr 58)
    (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (calibration : SchedulerCalibrationFrame s t) : SchedulerAdministrativeFrame s t := by
  refine ⟨width,offset,allocation,metadata,logStride,tag,inputCursor,?_,?_,calibration⟩
  · intro _ _ _ _
    rw [nat,real]
    exact ⟨rfl,rfl⟩
  · intro _ _ _
    rw [nat,real]
    exact ⟨rfl,rfl⟩

private theorem SchedulerAdministrativeFrame.mark {s t : ArithmeticState} (key value : ℕ)
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56) (allocation : t.nr 59 = s.nr 59)
    (metadata : t.nr 57 = s.nr 57) (logStride : t.nr 41 = s.nr 41) (tag : t.nr 63 = s.nr 63)
    (inputCursor : t.nr 58 = s.nr 58)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
    (real : t.rm = s.rm) (calibration : SchedulerCalibrationFrame s t) : SchedulerAdministrativeFrame s t := by
  refine ⟨width,offset,allocation,metadata,logStride,tag,inputCursor,?_,?_,calibration⟩
  · intro ctx fits positive i
    rw [nat,real,frameRemoval_store_context s key value ctx positive fits]
    exact ⟨rfl,rfl⟩
  · intro i _ room
    have address : s.nr 56 ≤ frameRemovalAddress (s.nr 2) (s.nr 56) key := by
      unfold frameRemovalAddress
      exact frameImported_ledgerAddress (by omega)
    rw [nat,real,Function.update_of_ne (by omega)]
    exact ⟨rfl,rfl⟩

private theorem SchedulerAdministrativeFrame.trans {s q t : ArithmeticState}
    (first : SchedulerAdministrativeFrame s q) (second : SchedulerAdministrativeFrame q t)
    (count : q.nm 0 ≤ s.nm 0) :
    SchedulerAdministrativeFrame s t := by
  refine ⟨second.width.trans first.width,second.offset.trans first.offset,second.allocation.trans first.allocation,
    second.metadata.trans first.metadata,second.logStride.trans first.logStride,
    second.initializeTag.trans first.initializeTag,second.inputCursor.trans first.inputCursor,?_,?_,?_⟩
  · intro ctx fits positive i
    have next := second.banks ctx (by rwa [first.width]) positive i
    rw [first.width,first.offset] at next
    exact ⟨next.1.trans (first.banks ctx fits positive i).1,next.2.trans (first.banks ctx fits positive i).2⟩
  · intro i below above
    obtain ⟨p,q⟩ := second.arrays i (by omega) (by rwa [first.offset])
    obtain ⟨r,z⟩ := first.arrays i below above
    exact ⟨p.trans r,q.trans z⟩
  · exact scheduler_calibration_specifications.2.1 first.calibration second.calibration

private theorem SchedulerLiveLedger.retirementRows_remove {regs : List (Bool × ℕ)} {s t : ArithmeticState}
    {batches : List PieceBatch} {key : ℕ} {rest : List PieceEdit}
    (old : SchedulerLiveLedger regs batches s)
    (next : SchedulerLiveLedger regs (advancePieceBatches batches (.remove key)) t)
    (slots : ∀ other, other ≠ key → next.slot other = old.slot other)
    (nodes : ∀ ctx, ctx ≠ old.slot key → next.nodes ctx = old.nodes ctx) :
    old.retirementRows (.remove key::rest) =
      (if old.slot key = 0 then 0 else (old.nodes (old.slot key)).length) + next.retirementRows rest := by
  let weight (b : PieceBatch) := (old.nodes (old.slot b.start.key)).length
  let active := batches.filter fun b => b.start.key == key
  let retained := batches.filter fun b => wasRemoved rest b.start.key && b.start.key != key
  have grouped : old.retirementRows (.remove key::rest) =
      (active.map weight).sum+(retained.map weight).sum := by
    have combine (xs : List PieceBatch) :
        ((xs.filter fun b => wasRemoved (.remove key::rest) b.start.key).map weight).sum =
          ((xs.filter fun b => b.start.key == key).map weight).sum+
            ((xs.filter fun b => wasRemoved rest b.start.key && b.start.key != key).map weight).sum := by
      induction xs with
      | nil => rfl
      | cons b rest' ih =>
        by_cases same : b.start.key = key
        · have head : wasRemoved (.remove key::rest) b.start.key = true := by
            simp [wasRemoved,isRemoval,same]
          simp only [List.filter_cons,head,if_true]
          simp [same,ih,Nat.add_assoc]
        · have head : wasRemoved (.remove key::rest) b.start.key = wasRemoved rest b.start.key := by
            simp [wasRemoved,isRemoval,same,Ne.symm same]
          simp only [List.filter_cons,head]
          cases marks : wasRemoved rest b.start.key <;>
            simp [same,marks,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    exact combine batches
  have kept : next.retirementRows rest = (retained.map weight).sum := by
    unfold SchedulerLiveLedger.retirementRows
    rw [show (advancePieceBatches batches (.remove key)).filter (fun b => wasRemoved rest b.start.key) = retained by
      simp [advancePieceBatches,retained,List.filter_filter,Bool.and_comm]]
    congr 1
    apply List.map_congr_left
    intro b member
    have both := List.mem_filter.mp member
    have other : b.start.key ≠ key := by
      intro same
      have hit : (wasRemoved rest b.start.key && (b.start.key != key)) = true := both.2
      simp [same] at hit
    rw [slots _ other]
    congr 1
    apply nodes
    intro same
    by_cases absent : old.slot key = 0
    · have positive := (old.allocated b both.1).1
      omega
    · have present : ∃ a ∈ batches, a.start.key = key := by
        by_contra none
        exact absent (old.absent key (fun a ha equal => none ⟨a,ha,equal⟩))
      obtain ⟨a,ha,equal⟩ := present
      have sameBatch := List.inj_on_of_nodup_map old.slots both.1 ha (by rwa [equal])
      exact other (sameBatch ▸ equal)
  rw [grouped,kept]
  congr 1
  by_cases absent : old.slot key = 0
  · have none : active = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b member
      have positive := (old.allocated b member).1
      by_cases equal : b.start.key = key
      · rw [equal,absent] at positive
        omega
      · simp [equal]
    simp [none,absent]
  · have present : ∃ b ∈ batches, b.start.key = key := by
      by_contra none
      exact absent (old.absent key (fun b hb equal => none ⟨b,hb,equal⟩))
    obtain ⟨b,member,equal⟩ := present
    have unique : active = [b] := by
      have all : batches.Nodup := old.keys.of_map
      have nodup : active.Nodup := all.filter _
      have contained (x : PieceBatch) : x ∈ active ↔ x = b := by
        simp only [active,List.mem_filter,beq_iff_eq]
        exact ⟨fun ⟨h,eq⟩ => List.inj_on_of_nodup_map old.keys h member (eq.trans equal.symm),
          fun eq => eq.symm ▸ ⟨member,equal⟩⟩
      cases contents : active with
      | nil =>
        have impossible := (contained b).2 rfl
        simp [contents] at impossible
      | cons x rest =>
        have same := (contained x).1 (by simp [contents])
        subst x
        have vacant : rest = [] := by
          cases rest with
          | nil => rfl
          | cons y tail =>
            have same := (contained y).1 (by simp [contents])
            subst y
            simp [contents] at nodup
        simp [vacant]
    simp [unique,absent,weight,equal]

private theorem SchedulerLiveLedger.retirementRows_other {regs : List (Bool × ℕ)} {s t : ArithmeticState}
    {before after : List PieceBatch} {edit : PieceEdit} {rest : List PieceEdit}
    (old : SchedulerLiveLedger regs before s) (next : SchedulerLiveLedger regs after t)
    (same : after = before) (slots : next.slot = old.slot) (nodes : next.nodes = old.nodes)
    (other : ∀ key, edit ≠ .remove key) :
    old.retirementRows (edit::rest) = next.retirementRows rest := by
  unfold SchedulerLiveLedger.retirementRows
  rw [slots,nodes,same]
  cases edit with
  | remove key => exact (other key rfl).elim
  | create key parents edges => rfl
  | eraseEdge key id => rfl

private theorem liveLedger_cast_fields {regs : List (Bool × ℕ)} {s : ArithmeticState}
    {bs cs : List PieceBatch} (same : bs = cs) (ledger : SchedulerLiveLedger regs bs s) :
    let target : SchedulerLiveLedger regs cs s := same ▸ ledger
    target.paused = ledger.paused ∧ target.slot = ledger.slot ∧ target.nodes = ledger.nodes := by
  subst cs
  exact ⟨rfl,rfl,rfl⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private wasRemoved isRemoval from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

private theorem AdaptiveRefresh.Main.Reduction.scheduler_administrative_frame_specifications :
  (∀ {s t : ArithmeticState}
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56) (allocation : t.nr 59 = s.nr 59)
    (metadata : t.nr 57 = s.nr 57) (logStride : t.nr 41 = s.nr 41) (tag : t.nr 63 = s.nr 63)
    (inputCursor : t.nr 58 = s.nr 58)
    (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (calibration : SchedulerCalibrationFrame s t),
    SchedulerAdministrativeFrame s t) ∧
  (∀ {s t : ArithmeticState} (key value : ℕ)
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56) (allocation : t.nr 59 = s.nr 59)
    (metadata : t.nr 57 = s.nr 57) (logStride : t.nr 41 = s.nr 41) (tag : t.nr 63 = s.nr 63)
    (inputCursor : t.nr 58 = s.nr 58)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
    (real : t.rm = s.rm) (calibration : SchedulerCalibrationFrame s t),
    SchedulerAdministrativeFrame s t) ∧
  (∀ {s q t : ArithmeticState}
    (first : SchedulerAdministrativeFrame s q) (second : SchedulerAdministrativeFrame q t)
    (count : q.nm 0 ≤ s.nm 0),
    SchedulerAdministrativeFrame s t) ∧
  (∀ {regs : List (Bool × ℕ)} {s t : ArithmeticState}
    {batches : List PieceBatch} {key : ℕ} {rest : List PieceEdit}
    (old : SchedulerLiveLedger regs batches s)
    (next : SchedulerLiveLedger regs (advancePieceBatches batches (.remove key)) t)
    (slots : ∀ other, other ≠ key → next.slot other = old.slot other)
    (nodes : ∀ ctx, ctx ≠ old.slot key → next.nodes ctx = old.nodes ctx),
    old.retirementRows (.remove key::rest) =
      (if old.slot key = 0 then 0 else (old.nodes (old.slot key)).length) + next.retirementRows rest) ∧
  (∀ {regs : List (Bool × ℕ)} {s t : ArithmeticState}
    {before after : List PieceBatch} {edit : PieceEdit} {rest : List PieceEdit}
    (old : SchedulerLiveLedger regs before s) (next : SchedulerLiveLedger regs after t)
    (same : after = before) (slots : next.slot = old.slot) (nodes : next.nodes = old.nodes)
    (other : ∀ key, edit ≠ .remove key),
    old.retirementRows (edit::rest) = next.retirementRows rest) ∧
  (∀ {regs : List (Bool × ℕ)} {s : ArithmeticState}
    {bs cs : List PieceBatch} (same : bs = cs) (ledger : SchedulerLiveLedger regs bs s),
    let target : SchedulerLiveLedger regs cs s := same ▸ ledger
    target.paused = ledger.paused ∧ target.slot = ledger.slot ∧ target.nodes = ledger.nodes) :=
  ⟨@SchedulerAdministrativeFrame.of_unchanged, @SchedulerAdministrativeFrame.mark, @SchedulerAdministrativeFrame.trans, @SchedulerLiveLedger.retirementRows_remove, @SchedulerLiveLedger.retirementRows_other, @liveLedger_cast_fields⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private ledgerInsertRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch

private theorem ledgerRowAppend_ledgerRowAddress_injective : (∀ {b offset slot index field slot' index' field' : ℕ}
    (hs : slot < 2^b) (ht : slot' < 2^b) (hf : field < 4) (hg : field' < 4)
    (eq : ledgerRowAddress b offset slot index field = ledgerRowAddress b offset slot' index' field'),
    slot = slot' ∧ index = index' ∧ field = field') :=
  scheduler_ledger_specifications.1

private theorem ledgerRowAppend_ledgerOwnerAddress_injective : (∀ (b offset : ℕ),
    Function.Injective (ledgerOwnerAddress b offset)) :=
  scheduler_ledger_specifications.2.2.2.1

private theorem ledgerRowAppend_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

private theorem LedgerNode.ledgerRowAppend_ne_owner : (∀ {b offset address : ℕ} (h : LedgerNode b offset address) (i : ℕ),
    address ≠ ledgerOwnerAddress b offset i) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.ledgerRowAppend_link_disjoint : (∀ {b offset a p f g : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (hf : f < 4) (hg : g < 4) (different : f ≠ g),
    a+f*(8*2^b) ≠ p+g*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.ledgerRowAppend_owner_ne_link : (∀ {b offset p field : ℕ} (pNode : LedgerNode b offset p)
    (i : ℕ),
    ledgerOwnerAddress b offset i ≠ p+field*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.ledgerRowAppend_ne_link : (∀ {b offset a p field : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (positive : 0 < field) (small : field < 4),
    a ≠ p+field*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.ledgerRowAppend_above : (∀ {b offset address : ℕ} (h : LedgerNode b offset address),
    offset ≤ address) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.1

private theorem LedgerCycle.ledgerRowAppend_congr : (∀ {mem next : ℕ → ℕ} {stride head : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (same : ∀ node ∈ head::nodes, next (node+stride) = mem (node+stride) ∧
      next (node+stride+stride) = mem (node+stride+stride)),
    LedgerCycle next stride head nodes) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ledgerRowAppend_ledgerCycle_first : (∀ (mem : ℕ → ℕ) (stride head : ℕ) (nodes : List ℕ)
    (cycle : LedgerCycle mem stride head nodes),
    mem (head+stride) = nodes.headD head) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem LedgerCycle.ledgerRowAppend_prepend : (∀ {mem updated : ℕ → ℕ} {stride head node : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (unique : (head::node::nodes).Nodup)
    (headNext : updated (head+stride) = node)
    (nodePrev : updated (node+stride+stride) = head)
    (nodeNext : updated (node+stride) = nodes.headD head)
    (firstPrev : updated (nodes.headD head+stride+stride) = node)
    (frameNext : ∀ p ∈ nodes, updated (p+stride) = mem (p+stride))
    (framePrev : ∀ p ∈ head::nodes, p ≠ nodes.headD head → updated (p+stride+stride) = mem (p+stride+stride)),
    LedgerCycle updated stride head (node::nodes)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem ledgerRowAppend_ledgerRowAddress_lt_row : (∀ {b offset slot i j : ℕ} (h : i < j),
    ledgerRowAddress b offset slot i 0 < ledgerRowAddress b offset slot j 0) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem SchedulerLedgerContents.append {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes nextNodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (edge : Edge) (fits : slot < 2^s.nr 2) (fresh : row slot index = none)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (output : readOutput t = readOutput s ++ [edge])
    (positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (owners : ∀ i < s.nm 0, t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)) =
      s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)))
    (ownerNew : t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)) =
      ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (cycles : ∀ ctx, 2 ≤ ctx → ctx < s.nr 59 →
      let head := ledgerRowAddress (s.nr 2) (s.nr 56) ctx 0 0
      (head::nextNodes ctx).Nodup ∧ LedgerCycle t.nm (8*2^s.nr 2) head (nextNodes ctx) ∧
      (∀ i, ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0 ∈ nextNodes ctx ↔
        (ledgerInsertRow row slot index edge ctx i).isSome = true) ∧
      (∀ addr ∈ nextNodes ctx, ∃ i, addr = ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0)) :
    SchedulerLedgerContents t (ledgerInsertRow row slot index edge) nextNodes := by
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
  let key := ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0
  have count : t.nm 0 = s.nm 0+1 := by simpa [readOutput] using congrArg List.length output
  have insert (ctx j : ℕ) : ledgerInsertRow row slot index edge ctx j =
      if ctx = slot ∧ j = index then some edge else row ctx j := by
    by_cases h : ctx = slot
    · subst ctx
      simp [ledgerInsertRow,Function.update_apply]
    · simp [ledgerInsertRow,Function.update_apply,h]
  have keyZero : s.nm key = 0 := by simpa [key,fresh] using book.rows slot index fits
  have oldDifferent (ctx j : ℕ) (inside : ctx < 2^s.nr 2) (p : ℕ)
      (atP : s.nm (ledgerRowAddress (s.nr 2) (s.nr 56) ctx (j+1) 0) = p+1) :
      ¬ (ctx = slot ∧ j = index) := by
    rintro ⟨rfl,rfl⟩
    change s.nm key = p+1 at atP
    omega
  refine ⟨by simpa [bits,floor] using positions,?_,?_,?_⟩
  · intro ctx j hc
    rw [bits] at hc
    simp only [bits,floor]
    by_cases eq : ctx = slot ∧ j = index
    · rw [insert,if_pos eq]
      obtain ⟨sameSlot,sameIndex⟩ := eq
      subst ctx
      subst j
      have node : LedgerNode (s.nr 2) (s.nr 56) key := ⟨slot,index+1,fits,rfl⟩
      refine ⟨s.nm 0,(positions key (s.nm 0) node).mpr ⟨by omega,ownerNew⟩,?_⟩
      rw [output,List.getElem?_append_right (by simp [readOutput])]
      simp [readOutput]
    · rw [insert,if_neg eq]
      let addr := ledgerRowAddress (s.nr 2) (s.nr 56) ctx (j+1) 0
      have node : LedgerNode (s.nr 2) (s.nr 56) addr := ⟨ctx,j+1,hc,rfl⟩
      have addrNe : addr ≠ key := by
        intro sameAddr
        have same := ledgerRowAppend_ledgerRowAddress_injective hc fits (by decide) (by decide) sameAddr
        exact eq ⟨same.1,by omega⟩
      have old := book.rows ctx j hc
      cases h : row ctx j with
      | none =>
        rw [h] at old
        change s.nm addr = 0 at old
        change t.nm addr = 0
        by_contra positive
        let p := t.nm addr-1
        obtain ⟨hp,atP⟩ := (positions addr p node).mp (by dsimp [p]; omega)
        by_cases prior : p < s.nm 0
        · have q := (book.positions addr p node).mpr ⟨prior,(owners p prior).symm.trans atP⟩
          omega
        · have last : p = s.nm 0 := by omega
          rw [last,ownerNew] at atP
          exact addrNe atP.symm
      | some value =>
        rw [h] at old
        obtain ⟨p,forward,valueAt⟩ := old
        obtain ⟨hp,atP⟩ := (book.positions addr p node).mp forward
        refine ⟨p,(positions addr p node).mpr ⟨by omega,(owners p hp).trans atP⟩,?_⟩
        rw [output,List.getElem?_append_left (by simpa [readOutput] using hp)]
        exact valueAt
  · intro p hp
    rw [bits,floor] at *
    by_cases prior : p < s.nm 0
    · obtain ⟨ctx,j,hc,present,atP⟩ := book.owners p prior
      have atJ := (book.positions _ p ⟨ctx,j+1,hc,rfl⟩).mpr ⟨prior,atP⟩
      exact ⟨ctx,j,hc,by simpa [insert,oldDifferent ctx j hc p atJ] using present,(owners p prior).trans atP⟩
    · have last : p = s.nm 0 := by omega
      subst p
      exact ⟨slot,index,fits,by simp [insert],ownerNew⟩
  · simpa [bits,floor,nextSlot] using cycles

private theorem SchedulerLedgerContents.append_physical {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (roomSlots : s.nr 59 ≤ 2^s.nr 2)
    (fresh : row slot index = none)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (headAt : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0)
    (stride : s.nr 41 = 8*2^s.nr 2)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (output : readOutput t = readOutput s ++ [cachedRow s])
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (changes : let p := s.nr 44
      let h := s.nr 45
      let d := s.nr 41
      let neighbor := s.nm (h+d)
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let indexed := Function.update (Function.update s.nm p (s.nm 0+1)) (owner (s.nm 0+1)) p
      let linked := Function.update (Function.update (Function.update (Function.update
        indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
      ∀ a, s.nr 56 ≤ a → t.nm a = linked a ∧ t.rm a = s.rm a) :
    SchedulerLedgerContents t (ledgerInsertRow row slot index (cachedRow s))
      (Function.update nodes slot (s.nr 44::nodes slot)) := by
  let p := s.nr 44
  let head := s.nr 45
  let d := 8*2^s.nr 2
  let next := s.nm (head+d)
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
  let isNode := LedgerNode (s.nr 2) (s.nr 56)
  let indexed := Function.update (Function.update s.nm p (s.nm 0+1)) (owner (s.nm 0+1)) p
  let linked := Function.update (Function.update (Function.update (Function.update
    indexed (p+d) next) (p+d+d) head) (head+d) p) (next+d+d) p
  have slotFits := allocated.2.trans_le roomSlots
  have pNode : isNode p := ⟨slot,index+1,slotFits,pointer⟩
  have hNode : isNode head := ⟨slot,0,slotFits,headAt⟩
  obtain ⟨oldUnique,oldCycle,oldMembers,oldTyped⟩ := book.ring slot allocated.1 allocated.2
  have nextAt : next = (nodes slot).headD head := by
    simpa only [next,head,headAt,d] using ledgerRowAppend_ledgerCycle_first _ _ _ _ oldCycle
  have nextMember : next ∈ head::nodes slot := by
    rw [nextAt]
    cases nodes slot <;> simp
  have atSlot (a : ℕ) (ha : a ∈ head::nodes slot) :
      ∃ i, a = ledgerRowAddress (s.nr 2) (s.nr 56) slot i 0 := by
    rcases List.mem_cons.mp ha with equal | inside
    · exact ⟨0,equal.trans headAt⟩
    · obtain ⟨i,eq⟩ := oldTyped a inside
      exact ⟨i+1,eq⟩
  have nNode : isNode next := by
    obtain ⟨i,eq⟩ := atSlot next nextMember
    exact ⟨slot,i,slotFits,eq⟩
  have atKey : p = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0 := pointer
  have atHead : head = ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0 := headAt
  have notPresent : p ∉ nodes slot := by rw [atKey,oldMembers]; simp [fresh]
  have pHead : p ≠ head := by
    rw [atKey,atHead]
    exact (ledgerRowAppend_ledgerRowAddress_lt_row (by omega : 0 < index+1)).ne'
  have pNext : p ≠ next := by
    intro equal
    have present : p ∈ head::nodes slot := by rw [equal]; exact nextMember
    exact (List.mem_cons.mp present).elim pHead notPresent
  have write (a : ℕ) (ha : s.nr 56 ≤ a) : t.nm a = linked a := by
    dsimp only at changes
    simpa only [p,head,d,next,owner,indexed,linked,stride] using (changes a ha).1
  have ownerChange (i : ℕ) : t.nm (owner i) = Function.update s.nm (owner (s.nm 0+1)) p (owner i) := by
    have above : s.nr 56 ≤ owner i := by
      unfold owner ledgerOwnerAddress
      exact ledgerRowAppend_address_outside_io (by omega)
    have noNode : owner i ≠ p := (pNode.ledgerRowAppend_ne_owner i).symm
    have noNodeNext : owner i ≠ p+d := by
      simpa only [d,Nat.one_mul] using pNode.ledgerRowAppend_owner_ne_link (field := 1) i
    have noNodePrev : owner i ≠ p+d+d := by
      simpa only [d,Nat.two_mul,Nat.add_assoc] using pNode.ledgerRowAppend_owner_ne_link (field := 2) i
    have noHead : owner i ≠ head+d := by
      simpa only [d,Nat.one_mul] using hNode.ledgerRowAppend_owner_ne_link (field := 1) i
    have noNext : owner i ≠ next+d+d := by
      simpa only [d,Nat.two_mul,Nat.add_assoc] using nNode.ledgerRowAppend_owner_ne_link (field := 2) i
    rw [write _ above]
    simp [linked,indexed,Function.update_apply,noNode,noNodeNext,noNodePrev,noHead,noNext]
  have links (a : ℕ) (node : isNode a) :
      t.nm (a+d) = (if a = head then p else if a = p then next else s.nm (a+d)) ∧
      t.nm (a+d+d) = (if a = next then p else if a = p then head else s.nm (a+d+d)) := by
    have sep (n : ℕ) (hn : isNode n) : a+d ≠ n+d+d ∧ a+d+d ≠ n+d := by
      constructor
      · simpa only [d,Nat.one_mul,Nat.two_mul,Nat.add_assoc] using
          (node.ledgerRowAppend_link_disjoint hn (f := 1) (g := 2) (by decide) (by decide) (by decide))
      · simpa only [d,Nat.one_mul,Nat.two_mul,Nat.add_assoc] using
          (node.ledgerRowAppend_link_disjoint hn (f := 2) (g := 1) (by decide) (by decide) (by decide))
    have leftNode : a+d ≠ p := by
      simpa only [d,Nat.one_mul] using (pNode.ledgerRowAppend_ne_link node (field := 1) (by decide) (by decide)).symm
    have rightNode : a+d+d ≠ p := by
      simpa only [d,Nat.two_mul,Nat.add_assoc] using (pNode.ledgerRowAppend_ne_link node (field := 2) (by decide) (by decide)).symm
    have leftOwner : a+d ≠ owner (s.nm 0+1) := by
      simpa only [d,Nat.one_mul] using (node.ledgerRowAppend_owner_ne_link (field := 1) (s.nm 0+1)).symm
    have rightOwner : a+d+d ≠ owner (s.nm 0+1) := by
      simpa only [d,Nat.two_mul,Nat.add_assoc] using (node.ledgerRowAppend_owner_ne_link (field := 2) (s.nm 0+1)).symm
    rw [write (a+d) (by have := node.ledgerRowAppend_above; omega),write (a+d+d) (by have := node.ledgerRowAppend_above; omega)]
    simp only [linked,indexed,Function.update_apply,if_neg (sep p pNode).1,if_neg (sep p pNode).2,
      if_neg (sep head hNode).2,if_neg (sep next nNode).1,if_neg leftNode,if_neg rightNode,
      if_neg leftOwner,if_neg rightOwner]
    simp
  apply book.append slot index (cachedRow s) slotFits fresh bits floor nextSlot output packed
  · intro i hi
    rw [ownerChange,Function.update_of_ne]
    intro eq
    have := ledgerRowAppend_ledgerOwnerAddress_injective (s.nr 2) (s.nr 56) eq
    omega
  · rw [ownerChange,Function.update_self]
    exact pointer
  · intro ctx lower upper
    by_cases same : ctx = slot
    · subst ctx
      have unique : (head::p::nodes slot).Nodup := by
        have prior : (head::nodes slot).Nodup := by rw [atHead]; exact oldUnique
        obtain ⟨headFresh,nodeUnique⟩ := List.nodup_cons.mp prior
        exact List.nodup_cons.mpr ⟨by simp [pHead.symm,headFresh],List.nodup_cons.mpr ⟨notPresent,nodeUnique⟩⟩
      have hold : LedgerCycle s.nm d head (nodes slot) := by simpa [head,headAt,d] using oldCycle
      have newCycle : LedgerCycle t.nm d head (p::nodes slot) := by
        apply hold.ledgerRowAppend_prepend unique
        · simp [(links head hNode).1]
        · simpa [pNext] using (links p pNode).2
        · simpa [pHead,nextAt] using (links p pNode).1
        · rw [← nextAt]
          simp [(links next nNode).2]
        · intro a h
          obtain ⟨i,eq⟩ := atSlot a (List.mem_cons_of_mem _ h)
          have notHead : a ≠ head := by
            intro equal
            have headIn : ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0 ∈ nodes slot := by
              rw [← atHead,← equal]
              exact h
            exact (List.nodup_cons.mp oldUnique).1 headIn
          have notP : a ≠ p := fun equal => notPresent (equal ▸ h)
          simpa [notHead,notP] using (links a ⟨slot,i,slotFits,eq⟩).1
        · intro a h notFirst
          obtain ⟨i,eq⟩ := atSlot a h
          have notP : a ≠ p := fun equal => by
            rcases List.mem_cons.mp h with e|e
            · exact pHead (equal.symm.trans e)
            · exact notPresent (equal ▸ e)
          have notNext : a ≠ next := fun eq => notFirst (eq.trans nextAt)
          have previous := (links a ⟨slot,i,slotFits,eq⟩).2
          rwa [if_neg notNext,if_neg notP] at previous
      refine ⟨by simpa [head,headAt] using unique,by simpa [head,headAt] using newCycle,?_,?_⟩
      · intro i
        have equal : ledgerRowAddress (s.nr 2) (s.nr 56) slot (i+1) 0 = p ↔ i = index := by
          rw [atKey]
          exact ⟨fun eq => by have := (ledgerRowAppend_ledgerRowAddress_injective slotFits slotFits (by decide) (by decide) eq).2.1; omega,
            fun equal => by rw [equal]⟩
        rw [Function.update_self,List.mem_cons,equal,oldMembers]
        by_cases eq : i = index <;> simp [ledgerInsertRow,Function.update_apply,eq]
      · intro a hit
        rw [Function.update_self] at hit
        rcases List.mem_cons.mp hit with rfl | h
        · exact ⟨index,pointer⟩
        · exact oldTyped a h
    · obtain ⟨unique,cycle,member,typed⟩ := book.ring ctx lower upper
      simp only [Function.update_of_ne same,ledgerInsertRow]
      refine ⟨unique,cycle.ledgerRowAppend_congr ?_,member,typed⟩
      intro a ha
      have ctxFits := upper.trans_le roomSlots
      obtain ⟨j,eq⟩ : ∃ j, a = ledgerRowAddress (s.nr 2) (s.nr 56) ctx j 0 := by
        rcases List.mem_cons.mp ha with hh | hm
        · exact ⟨0,hh⟩
        · obtain ⟨i,hi⟩ := typed a hm
          exact ⟨i+1,hi⟩
      have other (b : ℕ) (k : ℕ) (atK : b = ledgerRowAddress (s.nr 2) (s.nr 56) slot k 0) : a ≠ b := by
        intro equal
        rw [eq,atK] at equal
        exact same (ledgerRowAppend_ledgerRowAddress_injective ctxFits slotFits (by decide) (by decide) equal).1
      obtain ⟨k,atK⟩ := atSlot next nextMember
      have stable := links a ⟨ctx,j,ctxFits,eq⟩
      have noHead := other head 0 atHead
      have noNode := other p (index+1) atKey
      have noNext := other next k atK
      rw [if_neg noHead,if_neg noNode,if_neg noNext,if_neg noNode] at stable
      exact stable

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private ledgerInsertRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch

private theorem AdaptiveRefresh.Main.Reduction.scheduler_ledger_row_append_specifications :
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes nextNodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (edge : Edge) (fits : slot < 2^s.nr 2) (fresh : row slot index = none)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (output : readOutput t = readOutput s ++ [edge])
    (positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (owners : ∀ i < s.nm 0, t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)) =
      s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)))
    (ownerNew : t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)) =
      ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (cycles : ∀ ctx, 2 ≤ ctx → ctx < s.nr 59 →
      let head := ledgerRowAddress (s.nr 2) (s.nr 56) ctx 0 0
      (head::nextNodes ctx).Nodup ∧ LedgerCycle t.nm (8*2^s.nr 2) head (nextNodes ctx) ∧
      (∀ i, ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0 ∈ nextNodes ctx ↔
        (ledgerInsertRow row slot index edge ctx i).isSome = true) ∧
      (∀ addr ∈ nextNodes ctx, ∃ i, addr = ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0)),
    SchedulerLedgerContents t (ledgerInsertRow row slot index edge) nextNodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (roomSlots : s.nr 59 ≤ 2^s.nr 2)
    (fresh : row slot index = none)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (headAt : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0)
    (stride : s.nr 41 = 8*2^s.nr 2)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (output : readOutput t = readOutput s ++ [cachedRow s])
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (changes : let p := s.nr 44
      let h := s.nr 45
      let d := s.nr 41
      let neighbor := s.nm (h+d)
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let indexed := Function.update (Function.update s.nm p (s.nm 0+1)) (owner (s.nm 0+1)) p
      let linked := Function.update (Function.update (Function.update (Function.update
        indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
      ∀ a, s.nr 56 ≤ a → t.nm a = linked a ∧ t.rm a = s.rm a),
    SchedulerLedgerContents t (ledgerInsertRow row slot index (cachedRow s))
      (Function.update nodes slot (s.nr 44::nodes slot))) :=
  ⟨@SchedulerLedgerContents.append, @SchedulerLedgerContents.append_physical⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private retireHeadTest from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler

private theorem packedLedgerExecution_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.1

private theorem packedImported_registerFrame : (∀ (program : List ArithmeticInstruction) (field : Bool)
    (reg : ℕ) (h : ∀ op ∈ program, writtenRegister op ≠ some (field,reg))
    (s : ArithmeticState) (ticks : ℕ),
    let u := (arithmeticStep program)^[ticks] s
    if field then u.rr reg = s.rr reg else u.nr reg = s.nr reg) :=
  child_compiler_specifications.2.2.2.2.1

private theorem packedLedgerExecution_onlineStep_core_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem schedulerRetireHead_online : (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let link := s.machine.nr 45+s.machine.nr 41
    let first := s.machine.nm link
    let pc' := if first ≤ s.machine.nr 45 then pre.length+81 else pre.length+3
    let regs := Function.update (Function.update s.machine.nr 46 link) 44 first
    let t := (onlineStep P n m 0 T ε G false S ω)^[3] s
    t = {s with machine := {s.machine with pc := pc',nr := regs},work := s.work+3}) :=
  scheduler_frame_handler_specifications.2.2.1

private theorem schedulerContinueFrame_online : (∀ (pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ schedulerContinueFrameCode dispatch ++ post
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := dispatch,nr := Function.update s.machine.nr 1 1},work := s.work+2}) :=
  scheduler_frame_handler_specifications.2.2.2.1

private theorem LedgerNode.packedLedgerExecution_ne_link : (∀ {b offset a p field : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (positive : 0 < field) (small : field < 4),
    a ≠ p+field*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.packedLedgerExecution_owner_ne_link : (∀ {b offset p field : ℕ} (pNode : LedgerNode b offset p)
    (i : ℕ),
    ledgerOwnerAddress b offset i ≠ p+field*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem LedgerNode.packedLedgerExecution_above : (∀ {b offset address : ℕ} (h : LedgerNode b offset address),
    offset ≤ address) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.1

private theorem eraseLedgerOutput_positions : (∀ (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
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
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) owner t) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem eraseLedgerOutput_relocate : (∀ (base : ℕ),
    (eraseLedgerOutputCode 0).map (relocateBranch base) = eraseLedgerOutputCode base) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.1

private theorem eraseLedgerOutput_controls : (∀ (s : ArithmeticState) (ticks j : ℕ)
    (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ)),
    ((arithmeticStep (eraseLedgerOutputCode 0))^[ticks] s).nr j = s.nr j) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.1

private theorem appendLedgerOutput_readOutput : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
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
    (∀ a, 3*(s.nm 0+1) < a → t.nm a = links a ∧ t.rm a = s.rm a)) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.1

private theorem appendLedgerOutput_positions : (∀ (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (room : 3*(s.nm 0+1) < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (head : LedgerNode (s.nr 2) (s.nr 56) (s.nr 45))
    (next : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)))
    (fresh : s.nm (s.nr 44) = 0)
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s),
    let t := (arithmeticStep (appendLedgerOutputCode 0))^[4*s.nr 2+47] s
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem appendLedgerOutput_relocate : (∀ (base : ℕ),
    (appendLedgerOutputCode 0).map (relocateBranch base) = appendLedgerOutputCode base) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.1

private theorem appendLedgerOutput_controls : (∀ (s : ArithmeticState) (ticks j : ℕ)
    (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ)),
    ((arithmeticStep (appendLedgerOutputCode 0))^[ticks] s).nr j = s.nr j) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.1

private theorem eraseLedgerOutputCode_length : (∀ (base : ℕ),
    (eraseLedgerOutputCode base).length = 77) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.1

private def packedControls : List ℕ :=
  [1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61]

private theorem packed_preserves_tag {code : List ArithmeticInstruction} (s : ArithmeticState) (ticks : ℕ)
    (checked : code.all (fun op => decide (naturalDestination op ≠ some 63 ∧ realDestination op ≠ some 63)) = true) :
    ((arithmeticStep code)^[ticks] s).nr 63 = s.nr 63 := by
  have safe (op : ArithmeticInstruction) (member : op ∈ code) :=
    of_decide_eq_true (List.all_eq_true.mp checked op member)
  have safeNat : ∀ op ∈ code, writtenRegister op ≠ some (false, 63) := by
    intro op member
    have nat := (safe op member).1
    cases op <;> simp_all [writtenRegister, naturalDestination]
  exact packedImported_registerFrame code false 63 safeNat s ticks

private theorem schedulerPackedErase_online (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (position : ℕ)
    (layout : P = pre ++ (eraseLedgerOutputCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (ready : SchedulerEraseRow s.machine position) :
    let ticks := 8*s.machine.nr 2+71
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let p := s.machine.nr 44
    let d := s.machine.nr 41
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let tail := s.machine.nm (owner (s.machine.nm 0))
    let next := s.machine.nm (p+d)
    let prev := s.machine.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.machine.nm (owner (position+1)) tail)
      tail (position+1)) p 0
    let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length+77 ∧ t.machine.halted = false ∧
    t.machine.nm 0 = s.machine.nm 0-1 ∧
    (∀ i < t.machine.nm 0, (readOutput t.machine)[i]? = (readOutput s.machine)[if i = position then s.machine.nm 0-1 else i]?) ∧
    (∀ i, 3*s.machine.nm 0 < i → t.machine.nm i = writes i ∧ t.machine.rm i = s.machine.rm i) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) owner t.machine ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j) := by
  let start := {s with machine := {s.machine with pc := 0}}
  obtain ⟨target,stillLive,count,rows,banks,index⟩ := eraseLedgerOutput_positions start.machine rfl live position
    ready.indexed ready.inside ready.room ready.stride ready.node ready.last ready.next ready.prev ready.positions
  have entered : {start with machine := shiftPC pre.length start.machine} = s := by
    change {s with machine := {s.machine with pc := pre.length+0}} = s
    rw [Nat.add_zero,← pc]
  have assembly : embedCoreBlock pre (eraseLedgerOutputCode 0) post = P := by
    rw [layout]
    simp only [embedCoreBlock,List.map_map,Function.comp_def,← eraseLedgerOutput_relocate pre.length]
  have run := packedLedgerExecution_embedCoreBlock_liveRun pre (eraseLedgerOutputCode 0) post n m 0 T ε G false S ω start
    (8*s.machine.nr 2+71) running stillLive
  rw [assembly,entered] at run
  dsimp only
  rw [run]
  refine ⟨rfl,congrArg (pre.length+·) target,stillLive,count,rows,banks,index,?_⟩
  intro j safe
  obtain ordinary|tag := List.mem_append.mp (show j ∈ packedControls ++ [63] from safe)
  · exact eraseLedgerOutput_controls start.machine (8*s.machine.nr 2+71) j ordinary
  · obtain rfl := List.mem_singleton.mp tag
    exact packed_preserves_tag start.machine (8*s.machine.nr 2+71) (by decide)

private theorem schedulerPackedAppend_online (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (appendLedgerOutputCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (room : 3*(s.machine.nm 0+1) < s.machine.nr 56) (stride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (node : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 44))
    (head : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 45))
    (next : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm (s.machine.nr 45+s.machine.nr 41)))
    (fresh : s.machine.nm (s.machine.nr 44) = 0)
    (packed : LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56))
      (ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)) s.machine) :
    let ticks := 4*s.machine.nr 2+47
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let p := s.machine.nr 44
    let h := s.machine.nr 45
    let d := s.machine.nr 41
    let neighbor := s.machine.nm (h+d)
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let indexed := Function.update (Function.update s.machine.nm p (s.machine.nm 0+1)) (owner (s.machine.nm 0+1)) p
    let linked := Function.update (Function.update (Function.update (Function.update
      indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+50 ∧ t.machine.halted = false ∧
    readOutput t.machine = readOutput s.machine ++ [cachedRow s.machine] ∧
    (∀ a, 3*(s.machine.nm 0+1) < a → t.machine.nm a = linked a ∧ t.machine.rm a = s.machine.rm a) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) owner t.machine ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j) := by
  let start := {s with machine := {s.machine with pc := 0}}
  have headNe : s.machine.nr 45+s.machine.nr 41 ≠ s.machine.nr 44 := by
    simpa [stride] using (node.packedLedgerExecution_ne_link head (field := 1) (by decide) (by decide)).symm
  have ownerNe : s.machine.nr 45+s.machine.nr 41 ≠
      ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm 0+1) := by
    simpa [stride] using (head.packedLedgerExecution_owner_ne_link (field := 1) (s.machine.nm 0+1)).symm
  obtain ⟨output,target,alive,banks⟩ := appendLedgerOutput_readOutput start.machine rfl live
    room head.packedLedgerExecution_above node.packedLedgerExecution_above next.packedLedgerExecution_above headNe ownerNe
  have index := appendLedgerOutput_positions start.machine rfl live room stride node head next fresh packed
  have entered : {start with machine := shiftPC pre.length start.machine} = s := by
    change {s with machine := {s.machine with pc := pre.length+0}} = s
    rw [Nat.add_zero,← pc]
  have assembly : embedCoreBlock pre (appendLedgerOutputCode 0) post = P := by
    rw [layout]
    simp only [embedCoreBlock,List.map_map,Function.comp_def,← appendLedgerOutput_relocate pre.length]
  have run := packedLedgerExecution_embedCoreBlock_liveRun pre (appendLedgerOutputCode 0) post n m 0 T ε G false S ω start
    (4*s.machine.nr 2+47) running alive
  rw [assembly,entered] at run
  dsimp only
  rw [run]
  refine ⟨rfl,congrArg (pre.length+·) target,alive,output,banks,index,?_⟩
  intro j safe
  obtain ordinary|tag := List.mem_append.mp (show j ∈ packedControls ++ [63] from safe)
  · exact appendLedgerOutput_controls start.machine (4*s.machine.nr 2+47) j ordinary
  · obtain rfl := List.mem_singleton.mp tag
    exact packed_preserves_tag start.machine (4*s.machine.nr 2+47) (by decide)

set_option maxHeartbeats 900000 in

private theorem schedulerRetireLoop_row (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (position : ℕ)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (above : s.machine.nr 45 < s.machine.nm (s.machine.nr 45+s.machine.nr 41))
    (ready : SchedulerEraseRow {s.machine with
      nr := Function.update (Function.update s.machine.nr 46 (s.machine.nr 45+s.machine.nr 41)) 44
        (s.machine.nm (s.machine.nr 45+s.machine.nr 41))} position) :
    let ticks := 8*s.machine.nr 2+75
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let d := s.machine.nr 41
    let p := s.machine.nm (s.machine.nr 45+d)
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let tail := s.machine.nm (owner (s.machine.nm 0))
    let next := s.machine.nm (p+d)
    let prev := s.machine.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.machine.nm (owner (position+1)) tail)
      tail (position+1)) p 0
    let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧ t.machine.halted = false ∧
    t.machine.nm 0 = s.machine.nm 0-1 ∧
    (∀ i < t.machine.nm 0, (readOutput t.machine)[i]? = (readOutput s.machine)[if i = position then s.machine.nm 0-1 else i]?) ∧
    (∀ i, 3*s.machine.nm 0 < i → t.machine.nm i = writes i ∧ t.machine.rm i = s.machine.rm i) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) (ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)) t.machine ∧
    (∀ j, j ∈ ([1,2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j) := by
  let base := pre.length
  let run := onlineStep P n m 0 T ε G false S ω
  let front := pre ++ (retireHeadTest base).map OnlineInstruction.core
  let jump := OnlineInstruction.core (.jump base)
  let tail := schedulerContinueFrameCode dispatch ++ post
  let out := jump::tail
  have frontLen : front.length = base+3 := by simp [front,base,retireHeadTest]
  have eraseLayout : P = front ++ (eraseLedgerOutputCode front.length).map .core ++ out := by
    rw [layout,frontLen]
    simp only [schedulerRetireLoopCode,front,out,tail,jump,base,List.cons_append,List.nil_append,List.append_assoc]
  let node := s.machine.nm (s.machine.nr 45+s.machine.nr 41)
  let nr := Function.update (Function.update s.machine.nr 46 (s.machine.nr 45+s.machine.nr 41)) 44 node
  let u := {s with machine := {s.machine with pc := base+3,nr := nr},work := s.work+3}
  have tested : run^[3] s = u := by
    have head := schedulerRetireHead_online P pre post dispatch n m T ε G S ω s layout pc live running
    dsimp only at head
    rw [if_neg (Nat.not_le_of_gt above)] at head
    exact head
  have shaped : SchedulerEraseRow u.machine position := by
    cases ready with
    | mk indexed inside room stride victim last next prev positions =>
      exact ⟨indexed,inside,room,stride,victim,last,next,prev,positions⟩
  have checked := schedulerPackedErase_online P front out n m T ε G S ω u position eraseLayout
    frontLen.symm live running shaped
  dsimp only at checked
  let eraseTicks := 8*s.machine.nr 2+71
  let q := run^[eraseTicks] u
  obtain ⟨erased,atJump,alive,count,rows,banks,packed,keep⟩ := checked
  have fetch : P[q.machine.pc]? = some jump := by
    have jumpPC : q.machine.pc = front.length+77 := atJump
    have blockLen : ((eraseLedgerOutputCode front.length).map OnlineInstruction.core).length = 77 := by
      rw [List.length_map,eraseLedgerOutputCode_length]
    rw [jumpPC,eraseLayout,List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right front.length 77),Nat.add_sub_cancel_left,
      List.getElem?_append_right blockLen.le,blockLen,Nat.sub_self]
    rfl
  have coreFetch : (onlineCoreCode P)[q.machine.pc]? = some (.jump base) := by
    rw [onlineCoreCode,List.getElem?_map,fetch]
    rfl
  let t := {q with machine := {q.machine with pc := base},work := q.work+1}
  have qRunning : q.done = false := (congrArg InteractionState.done erased).trans running
  have finish : run q = t := by
    rw [show run q = _ from packedLedgerExecution_onlineStep_core_fetch P n m 0 T ε G false S ω q (.jump base) qRunning alive fetch]
    have qLive : q.machine.halted = false := alive
    simp [t,arithmeticStep,coreFetch,qLive]
  have reduced : run^[8*s.machine.nr 2+75] s = t := by
    rw [show 8*s.machine.nr 2+75 = 1+(eraseTicks+3) by dsimp [eraseTicks]; omega,
      Function.iterate_add_apply run 1,Function.iterate_add_apply run eraseTicks,Function.iterate_one,tested,finish]
  change let result := run^[8*s.machine.nr 2+75] s; _
  dsimp only
  rw [reduced]
  refine ⟨?_,rfl,alive,count,rows,?_,packed,?_⟩
  · have work : q.work+1 = s.work+(8*s.machine.nr 2+75) := by
      have charge := congrArg InteractionState.work erased
      change q.work = s.work+3+(8*s.machine.nr 2+71) at charge
      omega
    change {q with machine := t.machine,work := q.work+1} = _
    have eraseState : q = {u with machine := q.machine,work := u.work+eraseTicks} := erased
    rw [work,eraseState]
  · intro i above
    have original : 3*u.machine.nm 0 < i := above
    have preserved := banks i original
    change q.machine.nm i = _ ∧ q.machine.rm i = u.machine.rm i at preserved
    change q.machine.nm i = _ ∧ q.machine.rm i = s.machine.rm i
    simpa only [u,nr,node,Function.update_self,Function.update_of_ne (by decide : 2 ≠ 46),
      Function.update_of_ne (by decide : 2 ≠ 44),Function.update_of_ne (by decide : 56 ≠ 46),
      Function.update_of_ne (by decide : 56 ≠ 44),Function.update_of_ne (by decide : 41 ≠ 46),
      Function.update_of_ne (by decide : 41 ≠ 44)] using preserved
  · intro j «protected»
    let retained : List ℕ := [1,2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63]
    have member : j ∈ retained := «protected»
    have subset : retained.Sublist (packedControls ++ [63]) := by decide
    have unchanged : q.machine.nr j = u.machine.nr j := keep j (subset.subset member)
    have noRow : j ≠ 44 := fun equal => (by decide : 44 ∉ retained) (equal ▸ member)
    have noLink : j ≠ 46 := fun equal => (by decide : 46 ∉ retained) (equal ▸ member)
    have selected : u.machine.nr j = s.machine.nr j := by
      change nr j = s.machine.nr j
      simp only [nr,Function.update_of_ne noRow,Function.update_of_ne noLink]
    exact unchanged.trans selected

private theorem schedulerRetireLoop_end (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nm (s.machine.nr 45+s.machine.nr 41) = s.machine.nr 45) :
    let nr := Function.update (Function.update (Function.update s.machine.nr 46 (s.machine.nr 45+s.machine.nr 41))
      44 (s.machine.nr 45)) 1 1
    (onlineStep P n m 0 T ε G false S ω)^[5] s =
      {s with machine := {s.machine with pc := dispatch,nr := nr},work := s.work+5} := by
  let run := onlineStep P n m 0 T ε G false S ω
  let code := (retireHeadTest pre.length).map OnlineInstruction.core ++
    (eraseLedgerOutputCode (pre.length+3)).map OnlineInstruction.core ++ [.core (.jump pre.length)]
  let front := pre++code
  have len : front.length = pre.length+81 := by
    simp [front,code,retireHeadTest,eraseLedgerOutputCode_length]
  have shape : P = front ++ schedulerContinueFrameCode dispatch ++ post := by
    simpa [front,code,schedulerRetireLoopCode,List.append_assoc] using layout
  have test := schedulerRetireHead_online P pre post dispatch n m T ε G S ω s layout pc live running
  dsimp only at test
  rw [empty,if_pos le_rfl] at test
  let u := run^[3] s
  have next := schedulerContinueFrame_online front post dispatch n m T ε G S ω u
    (by rw [show u = _ from test,len]) (by rw [show u = _ from test]; exact live)
    (by rw [show u = _ from test]; exact running)
  dsimp only at next ⊢
  rw [← shape] at next
  rw [show (5 : ℕ) = 2+3 by decide,Function.iterate_add_apply run 2 3]
  rw [show run^[2] u = _ from next,show u = _ from test]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_packed_ledger_execution_specifications :
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (position : ℕ)
    (layout : P = pre ++ (eraseLedgerOutputCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (ready : SchedulerEraseRow s.machine position),
    let ticks := 8*s.machine.nr 2+71
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let p := s.machine.nr 44
    let d := s.machine.nr 41
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let tail := s.machine.nm (owner (s.machine.nm 0))
    let next := s.machine.nm (p+d)
    let prev := s.machine.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.machine.nm (owner (position+1)) tail)
      tail (position+1)) p 0
    let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length+77 ∧ t.machine.halted = false ∧
    t.machine.nm 0 = s.machine.nm 0-1 ∧
    (∀ i < t.machine.nm 0, (readOutput t.machine)[i]? = (readOutput s.machine)[if i = position then s.machine.nm 0-1 else i]?) ∧
    (∀ i, 3*s.machine.nm 0 < i → t.machine.nm i = writes i ∧ t.machine.rm i = s.machine.rm i) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) owner t.machine ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (appendLedgerOutputCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (room : 3*(s.machine.nm 0+1) < s.machine.nr 56) (stride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (node : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 44))
    (head : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 45))
    (next : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm (s.machine.nr 45+s.machine.nr 41)))
    (fresh : s.machine.nm (s.machine.nr 44) = 0)
    (packed : LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56))
      (ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)) s.machine),
    let ticks := 4*s.machine.nr 2+47
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let p := s.machine.nr 44
    let h := s.machine.nr 45
    let d := s.machine.nr 41
    let neighbor := s.machine.nm (h+d)
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let indexed := Function.update (Function.update s.machine.nm p (s.machine.nm 0+1)) (owner (s.machine.nm 0+1)) p
    let linked := Function.update (Function.update (Function.update (Function.update
      indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+50 ∧ t.machine.halted = false ∧
    readOutput t.machine = readOutput s.machine ++ [cachedRow s.machine] ∧
    (∀ a, 3*(s.machine.nm 0+1) < a → t.machine.nm a = linked a ∧ t.machine.rm a = s.machine.rm a) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) owner t.machine ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (position : ℕ)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (above : s.machine.nr 45 < s.machine.nm (s.machine.nr 45+s.machine.nr 41))
    (ready : SchedulerEraseRow {s.machine with
      nr := Function.update (Function.update s.machine.nr 46 (s.machine.nr 45+s.machine.nr 41)) 44
        (s.machine.nm (s.machine.nr 45+s.machine.nr 41))} position),
    let ticks := 8*s.machine.nr 2+75
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let d := s.machine.nr 41
    let p := s.machine.nm (s.machine.nr 45+d)
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let tail := s.machine.nm (owner (s.machine.nm 0))
    let next := s.machine.nm (p+d)
    let prev := s.machine.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.machine.nm (owner (position+1)) tail)
      tail (position+1)) p 0
    let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧ t.machine.halted = false ∧
    t.machine.nm 0 = s.machine.nm 0-1 ∧
    (∀ i < t.machine.nm 0, (readOutput t.machine)[i]? = (readOutput s.machine)[if i = position then s.machine.nm 0-1 else i]?) ∧
    (∀ i, 3*s.machine.nm 0 < i → t.machine.nm i = writes i ∧ t.machine.rm i = s.machine.rm i) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) (ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)) t.machine ∧
    (∀ j, j ∈ ([1,2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nm (s.machine.nr 45+s.machine.nr 41) = s.machine.nr 45),
    let nr := Function.update (Function.update (Function.update s.machine.nr 46 (s.machine.nr 45+s.machine.nr 41))
      44 (s.machine.nr 45)) 1 1
    (onlineStep P n m 0 T ε G false S ω)^[5] s =
      {s with machine := {s.machine with pc := dispatch,nr := nr},work := s.work+5}) :=
  ⟨@schedulerPackedErase_online, @schedulerPackedAppend_online, @schedulerRetireLoop_row, @schedulerRetireLoop_end⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private rememberRemaining replayRemoval replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable





private theorem frameCursor_advance : (∀ {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s t : InteractionState}
    (atHeader : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (buffer : readOutput (activeChildState t.machine childPC) = rows)
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1)),
    SchedulerFrameCursor entry childPC bits root floor rows rest t) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.2.2.2.2.2

private theorem schedulerReplayRemoval_online : (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (replayRemoval pre.length again).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2)
    (bound : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)) ≤
      s.machine.nr 50),
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)
    let last := s.machine.nm address = s.machine.nr 50
    let ticks := if last then 8*s.machine.nr 2+40 else 4*s.machine.nr 2+20
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nm = (if last then Function.update s.machine.nm address 0 else s.machine.nm) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j) :=
  scheduler_frame_execution_specifications.2.2.2.1

private theorem frameRemoval_store_output : (∀ {s t : ArithmeticState} (key value pc : ℕ)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
    (real : t.rm = s.rm) (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (active : 0 < s.nr 1) (fits : s.nr 1 < 2^s.nr 2),
    readOutput (activeChildState t pc) = readOutput (activeChildState s pc)) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.1

private theorem frameRemoval_store_marks : (∀ (s : ArithmeticState) (key value : ℕ) (marks : ℕ → ℕ)
    (same : ∀ index, s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) index) = marks index)
    (index : ℕ),
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value
        (frameRemovalAddress (s.nr 2) (s.nr 56) index) = Function.update marks key value index) :=
  scheduler_frame_table_specifications.2.2.2.2.1

private theorem decodeEdits_frame_at : (∀ {fuel i : ℕ} {rows : Graph} {edit : PieceEdit}
    {rest : List PieceEdit} (decodes : decodeEdits (fuel+1) (rows.drop i) = some (edit::rest)),
    decodeEdits fuel (rows.drop (i+pieceEditRecords edit)) = some rest ∧
      match edit with
      | .remove key => ∃ row, rows[i]? = some row ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, rows[i]? = some row ∧ row.id = 1 ∧
          row.u = key ∧ row.v = edgeId
      | .create key parents edges => ∃ row dims,
          rows[i]? = some row ∧ rows[i+1]? = some dims ∧ row.id = 2 ∧ row.u = key ∧
          dims.id = parents.length ∧ dims.u = edges.length) :=
  scheduler_edit_dispatch_specifications.2.2.2.2.2.2.1

private theorem replayEdits_pieceEditRecords_sum_of_decode : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

private theorem replayEdits_physicalChildCell_add : (∀ (s : ArithmeticState) (i k : ℕ),
    physicalChildCell s (i+k) = physicalChildCell s i + k*(2*2^s.nr 2)) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem frameRecordCount_positive : (∀ (edit : PieceEdit) (rest : List PieceEdit),
    frameRecordCount rest < frameRecordCount (edit :: rest)) :=
  scheduler_frame_normalization_specifications.2.2.2.1

private theorem lastRemovalRank_le : (∀ (key : ℕ) (edits : List PieceEdit),
    lastRemovalRank key edits ≤ frameRecordCount edits) :=
  scheduler_frame_normalization_specifications.2.1

private theorem lastRemovalRank_replay_step : (∀ (edit : PieceEdit) (rest : List PieceEdit),
    let table := fun key => lastRemovalRank key (edit :: rest)
    let next := match edit with
      | .remove key => if table key = frameRecordCount (edit :: rest) then Function.update table key 0 else table
      | _ => table
    next = fun key => lastRemovalRank key rest) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.1

private theorem lastRemovalRank_eq_zero : (∀ (key : ℕ) (edits : List PieceEdit),
    lastRemovalRank key edits = 0 ↔ PieceEdit.remove key ∉ edits) :=
  scheduler_frame_normalization_specifications.2.2.1



private theorem replayEdits_birthPayload : (∀ (s : ArithmeticState) (childPC fuel i key : ℕ)
    (rows : Graph) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit)
    (decoded : decodeEdits (fuel+1) (rows.drop i) = some (.create key parents edges::rest))
    (buffer : readOutput (activeChildState s childPC) = rows)
    (cursor : s.nr 28 = physicalChildCell s (3*(i+2)+1)) (stride : s.nr 12 = 2*2^s.nr 2)
    (labels : s.nr 10 = parents.length) (count : s.nr 11 = edges.length)
    (room : s.nr 58+childInputCells parents.length edges.length ≤ s.nr 56),
    SchedulerBirthPayload s parents edges) :=
  scheduler_replay_header_specifications.2.1







private theorem schedulerReplay_remove (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.remove key::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.remove key::rest)) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+56,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
      (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
      t.machine.nm = (if lastRemovalRank key (.remove key::rest) = frameRecordCount (.remove key::rest) then
        Function.update s.machine.nm (frameRemovalAddress bits floor key) 0 else s.machine.nm) ∧
      t.machine.rm = s.machine.rm ∧ t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
      t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58 := by
  let base := pre.length
  let parser := rememberRemaining ++ schedulerEditDispatchCode (base+2) publish (base+28) (base+74) (base+98)
  let front := pre ++ parser.map OnlineInstruction.core
  let tail := replayIfSurvives (base+74) base erase ++ replayIfSurvives (base+98) (base+122) birth ++
    skipBirthPayloadCode.map (relocateBranch (base+122)) ++ [.jump base]
  let suffix := tail.map OnlineInstruction.core ++ post
  let P := pre ++ (schedulerFrameReplayCode base publish erase birth).map .core ++ post
  let run := onlineStep P n m 0 T ε G false S ω
  have frontLen : front.length = base+28 := by
    rw [show front.length = base+parser.length by simp only [front,base,List.length_append,List.length_map]]
    rfl
  have layout : P = front ++ (replayRemoval (base+28) base).map .core ++ suffix := by
    simp only [P,front,parser,tail,suffix,schedulerFrameReplayCode,Nat.add_assoc,List.map_append,List.append_assoc]
  have clearCode : P = front ++ (replayRemoval front.length base).map .core ++ suffix := by
    simpa only [frontLen] using layout
  have parserCode : P = pre ++ parser.map .core ++ ((replayRemoval (base+28) base).map .core ++ suffix) := by
    rw [layout]
    exact List.append_assoc front ((replayRemoval (base+28) base).map .core) suffix
  let i := rows.length-frameRecordCount (.remove key::rest)
  obtain ⟨fuel,decodes⟩ := replayDecodedHead ready
  obtain ⟨e,row,tag,keyAt⟩ := (decodeEdits_frame_at decodes).2
  have count : 0 < s.machine.nr 60 := by
    rw [ready.count]
    exact (Nat.zero_le _).trans_lt (frameRecordCount_positive (.remove key) rest)
  have stride : s.machine.nr 12 = 2*2^s.machine.nr 2 := by rw [ready.stride,ready.width]
  have parsed := schedulerCountedDispatch_online P pre ((replayRemoval (base+28) base).map .core ++ suffix)
    publish (base+28) (base+74) (base+98) childPC i n m T ε G S ω s parserCode ready.pc ready.live ready.running
    count ready.cursor stride (by rwa [ready.buffer]) tag (by decide) (by intro impossible; contradiction)
  dsimp only at parsed
  let u := run^[16] s
  obtain ⟨state,alive,atClear,rank,parsedKey,_,nat,real,short,_,controls⟩ := parsed
  have uNat : u.machine.nm = s.machine.nm := nat
  obtain ⟨remaining,next⟩ := short (by decide)
  have slot : u.machine.nr 1 = s.machine.nr 1 := controls 1 (by decide)
  have width : u.machine.nr 2 = s.machine.nr 2 := controls 2 (by decide)
  have offset : u.machine.nr 56 = s.machine.nr 56 := controls 56 (by decide)
  have stepSize : u.machine.nr 12 = s.machine.nr 12 := controls 12 (by decide)
  have unchanged := width.trans ready.width
  have rankAt : u.machine.nr 50 = frameRecordCount (.remove key::rest) := rank.trans ready.count
  have key' : u.machine.nr 27 = key := parsedKey.trans keyAt
  have mark : u.machine.nm (frameRemovalAddress (u.machine.nr 2) (u.machine.nr 56) (u.machine.nr 27)) =
      lastRemovalRank key (.remove key::rest) := by
    rw [uNat,key',unchanged,offset,ready.offset]
    exact marks key
  have bound : u.machine.nm (frameRemovalAddress (u.machine.nr 2) (u.machine.nr 56) (u.machine.nr 27)) ≤
      u.machine.nr 50 := by
    rw [mark,rankAt]
    exact lastRemovalRank_le key (.remove key::rest)
  have uRunning : u.done = false := (congrArg InteractionState.done state).trans ready.running
  have uStride : u.machine.nr 12 = 2*2^u.machine.nr 2 := by rw [stepSize,width,stride]
  have clear := schedulerReplayRemoval_online P front suffix base n m T ε G S ω u clearCode
    (atClear.trans frontLen.symm) alive uRunning uStride bound
  dsimp only at clear
  rw [mark,rankAt,unchanged] at clear
  let last := lastRemovalRank key (.remove key::rest) = frameRecordCount (.remove key::rest)
  let more := if last then 8*bits+40 else 4*bits+20
  let t := run^[more] u
  obtain ⟨finished,returned,stillLive,writes,rm,_,keep⟩ := clear
  have tslot : t.machine.nr 1 = s.machine.nr 1 := (keep 1 (by decide) (by decide)).trans slot
  have twidth : t.machine.nr 2 = s.machine.nr 2 := (keep 2 (by decide) (by decide)).trans width
  have toffset : t.machine.nr 56 = s.machine.nr 56 := (keep 56 (by decide) (by decide)).trans offset
  have tstride : t.machine.nr 12 = s.machine.nr 12 := (keep 12 (by decide) (by decide)).trans stepSize
  have real' : t.machine.rm = s.machine.rm := rm.trans real
  have store : t.machine.nm = (if last then
      Function.update s.machine.nm (frameRemovalAddress bits floor key) 0 else s.machine.nm) := by
    change t.machine.nm = _
    rw [show t.machine.nm = _ from writes,uNat,offset,ready.offset,key']
  have status : t = {s with machine := t.machine,work := s.work+(more+16)} :=
    administrative_work (a := 16) (b := more) state finished
  have raw : readOutput (activeChildState t.machine childPC) = rows := by
    rw [← ready.buffer]
    by_cases h : last
    · have written : t.machine.nm = Function.update s.machine.nm
          (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) 0 := by
        rw [store,if_pos h,ready.width,ready.offset]
      exact frameRemoval_store_output key 0 childPC written real' tslot twidth toffset
        (by rwa [ready.slot]) (by rwa [ready.slot,ready.width])
    · have untouched : t.machine.nm = s.machine.nm := store.trans (if_neg h)
      simp only [readOutput,activeChildState,untouched,real',tslot,twidth,toffset]
  change ∃ ticks ≤ _, let t := run^[ticks] s; _
  refine ⟨more+16,?_,?_⟩
  · dsimp only [more]
    split <;> omega
  · rw [Function.iterate_add_apply run more 16]
    refine ⟨status,frameCursor_advance ready returned stillLive ?_ raw tslot twidth toffset tstride ?_ ?_,?_,store,real',
      (keep 57 (by decide) (by decide)).trans (controls 57 (by decide)),
      (keep 59 (by decide) (by decide)).trans (controls 59 (by decide)),
      (keep 41 (by decide) (by decide)).trans (controls 41 (by decide)),
      (keep 63 (by decide) (by decide)).trans (controls 63 (by decide)),
      (keep 58 (by decide) (by decide)).trans (controls 58 (by decide))⟩
    · exact (congrArg InteractionState.done status).trans ready.running
    · exact (keep 60 (by decide) (by decide)).trans remaining
    · exact (keep 28 (by decide) (by decide)).trans next
    · intro index
      have update := congrFun (lastRemovalRank_replay_step (.remove key) rest) index
      change (if last then Function.update (fun k => lastRemovalRank k (.remove key::rest)) key 0
        else fun k => lastRemovalRank k (.remove key::rest)) index = _ at update
      rw [← update,store]
      by_cases h : last
      · simp only [if_pos h]
        have original (k : ℕ) : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) k) =
            lastRemovalRank k (.remove key::rest) := by rw [ready.width,ready.offset,marks]
        simpa only [ready.width,ready.offset] using frameRemoval_store_marks s.machine key 0 _ original index
      · simpa only [if_neg h] using marks index

private theorem schedulerReplay_transientBirth (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.create key parents edges::rest))
    (later : PieceEdit.remove key ∈ rest) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 8*bits+62
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
    (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58 := by
  let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
  let run := onlineStep P n m 0 T ε G false S ω
  let edit := PieceEdit.create key parents edges
  let i := rows.length-frameRecordCount (edit::rest)
  obtain ⟨fuel,decodes⟩ := replayDecodedHead ready
  obtain ⟨e,dims,row,dimensions,tag,keyAt,labels,edgesAt⟩ := (decodeEdits_frame_at decodes).2
  have count : 0 < s.machine.nr 60 := by
    rw [ready.count]
    exact (Nat.zero_le _).trans_lt (frameRecordCount_positive edit rest)
  have stride : s.machine.nr 12 = 2*2^s.machine.nr 2 := by rw [ready.stride,ready.width]
  have tails (k : ℕ) : lastRemovalRank k (edit::rest) = lastRemovalRank k rest :=
    congrFun (lastRemovalRank_replay_step edit rest) k
  have mark : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u) = lastRemovalRank key rest := by
    rw [ready.width,ready.offset,keyAt,marks,tails]
  have nonzero : lastRemovalRank key rest ≠ 0 := fun h => (lastRemovalRank_eq_zero key rest).mp h later
  have smaller : lastRemovalRank key rest < s.machine.nr 60 := by
    rw [ready.count]
    exact (lastRemovalRank_le key rest).trans_lt (frameRecordCount_positive edit rest)
  have started := schedulerReplay_birthHeader_online pre post publish erase birth childPC i n m T ε G S ω s
    ready.pc ready.live ready.running count ready.cursor stride (by rwa [ready.buffer]) tag (by rwa [ready.buffer])
  dsimp only at started
  rw [mark,if_neg nonzero,if_pos ⟨Nat.pos_of_ne_zero nonzero,smaller⟩,ready.width] at started
  let u := run^[4*bits+49] s
  obtain ⟨status,atSkip,alive,_,uLabels,uEdges,left,next,nat,real,slot,width,stepSize,offset,protect⟩ := started
  have uBits : u.machine.nr 2 = bits := width
  have uRunning : u.done = false := (congrArg InteractionState.done status).trans ready.running
  have skipped := schedulerReplay_birthSkip_online pre post publish erase birth n m T ε G S ω u atSkip alive uRunning
  dsimp only at skipped
  rw [uBits] at skipped
  let t := run^[4*bits+13] u
  obtain ⟨doneState,atDispatch,stillLive,after,remaining,nat',real',keep⟩ := skipped
  have tNat : t.machine.nm = s.machine.nm := nat'.trans nat
  have tReal : t.machine.rm = s.machine.rm := real'.trans real
  have tSlot : t.machine.nr 1 = s.machine.nr 1 := (keep 1 (by decide) (by decide)).trans slot
  have tBits : t.machine.nr 2 = s.machine.nr 2 :=
    (keep 2 (by decide) (by decide)).trans (uBits.trans ready.width.symm)
  have tStride : t.machine.nr 12 = s.machine.nr 12 := (keep 12 (by decide) (by decide)).trans stepSize
  have tOffset : t.machine.nr 56 = s.machine.nr 56 := (keep 56 (by decide) (by decide)).trans offset
  have finished : t = {s with machine := t.machine,work := s.work+(8*bits+62)} := by
    have charged := administrative_work (a := 4*bits+49) (b := 4*bits+13) status doneState
    rw [show (4*bits+13)+(4*bits+49) = 8*bits+62 by omega] at charged
    exact charged
  have cursor' : t.machine.nr 28 = physicalChildCell s.machine (3*(i+pieceEditRecords edit)+1) := by
    rw [show t.machine.nr 28 = _ from after,show u.machine.nr 28 = _ from next,
      show u.machine.nr 10 = _ from uLabels,show u.machine.nr 11 = _ from uEdges,labels,edgesAt]
    have index : 3*(i+pieceEditRecords edit)+1 = (3*(i+2)+1)+3*(parents.length+edges.length) := by
      change 3*(i+(2+parents.length+edges.length))+1 = _
      omega
    rw [index,replayEdits_physicalChildCell_add s.machine (3*(i+2)+1) (3*(parents.length+edges.length)),ready.width]
    ring
  change let result := run^[8*bits+62] s; _
  dsimp only
  have reached : run^[8*bits+62] s = t := by
    rw [show 8*bits+62 = (4*bits+13)+(4*bits+49) by omega,Function.iterate_add_apply run] <;> rfl
  rw [reached]
  refine ⟨finished,frameCursor_advance ready atDispatch stillLive ?_ ?_ tSlot tBits tOffset tStride ?_ cursor',?_,tNat,tReal,
    (keep 57 (by decide) (by decide)).trans (protect 57 (by decide)),
    (keep 59 (by decide) (by decide)).trans (protect 59 (by decide)),
    (keep 41 (by decide) (by decide)).trans (protect 41 (by decide)),
    (keep 63 (by decide) (by decide)).trans (protect 63 (by decide)),
    (keep 58 (by decide) (by decide)).trans (protect 58 (by decide))⟩
  · exact (congrArg InteractionState.done finished).trans ready.running
  · rw [← ready.buffer]
    simp only [readOutput,activeChildState,tNat,tReal,tSlot,tBits,tOffset]
  · rw [show t.machine.nr 60 = _ from remaining,show u.machine.nr 60 = _ from left,labels,edgesAt]
    change s.machine.nr 60-2-parents.length-edges.length = s.machine.nr 60-(2+parents.length+edges.length)
    omega
  · intro k
    rw [tNat,marks,tails]

private theorem schedulerReplay_prepareBirth (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+48
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = birth ∧ t.machine.halted = false ∧
    SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = root ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
    t.machine.nr 12 = 2*2^bits ∧
    t.machine.nr 28 + (parents.length+edges.length)*(3*t.machine.nr 12) =
      physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let i := rows.length-frameRecordCount (.create key parents edges::rest)
  obtain ⟨fuel,decodes⟩ := replayDecodedHead ready
  obtain ⟨edge,dims,row,dimensions,tag,ekey,parentCount,edgeCount⟩ := (decodeEdits_frame_at decodes).2
  have count : 0 < s.machine.nr 60 := by
    rw [ready.count]
    exact (Nat.zero_le _).trans_lt (frameRecordCount_positive (.create key parents edges) rest)
  have stride : s.machine.nr 12 = 2*2^s.machine.nr 2 := by rw [ready.stride,ready.width]
  have zero : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) edge.u) = 0 := by
    rwa [ready.width,ready.offset,ekey]
  have started := schedulerReplay_birthHeader_online pre post publish erase birth childPC i n m T ε G S ω s
    ready.pc ready.live ready.running count ready.cursor stride (by rwa [ready.buffer]) tag (by rwa [ready.buffer])
  dsimp only at started
  rw [zero,if_pos rfl,ready.width] at started
  simp only [Nat.lt_irrefl,false_and,if_false] at started
  obtain ⟨work,atBirth,live,keyAt,parentAt,edgeAt,left,atPayload,nat,real,slot,width,step,floorAt,keep⟩ := started
  let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
  let t := (onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s
  have widthAt : t.machine.nr 2 = s.machine.nr 2 := width.trans ready.width.symm
  have natAt : t.machine.nm = s.machine.nm := nat
  have realAt : t.machine.rm = s.machine.rm := real
  have slotAt : t.machine.nr 1 = s.machine.nr 1 := slot
  have floorReg : t.machine.nr 56 = s.machine.nr 56 := floorAt
  have stepReg : t.machine.nr 12 = s.machine.nr 12 := step
  have restored : readOutput (activeChildState t.machine childPC) = rows := by
    rw [← ready.buffer]
    simp only [readOutput,activeChildState,contextBankView,natAt,realAt,slotAt,widthAt,floorReg]
  refine ⟨work,atBirth,live,?_,keyAt.trans ekey,?_,nat,real,slot.trans ready.slot,width,
    floorAt.trans ready.offset,step.trans ready.stride,?_,?_⟩
  · apply replayEdits_birthPayload _ childPC fuel i key rows parents edges rest decodes restored
    · rw [physicalChildCell,widthAt,slotAt,floorReg]
      exact atPayload
    · rw [stepReg,widthAt]
      exact stride
    · exact parentAt.trans parentCount
    · exact edgeAt.trans edgeCount
    · rwa [keep 58 (by decide),floorAt,ready.offset]
  · rw [left,ready.count,parentCount,edgeCount]
    simp only [frameRecordCount,List.map_cons,List.sum_cons,pieceEditRecords]
    omega
  · have records := replayEdits_pieceEditRecords_sum_of_decode decodes
    rw [List.length_drop] at records
    change frameRecordCount (.create key parents edges::rest) = _ at records
    have inside : frameRecordCount (.create key parents edges::rest) ≤ rows.length :=
      records.trans_le (Nat.sub_le _ _)
    have index : 3*(rows.length-frameRecordCount rest)+1 =
        (3*(i+2)+1)+3*(parents.length+edges.length) := by
      dsimp [i]
      simp only [frameRecordCount,List.map_cons,List.sum_cons,pieceEditRecords] at inside ⊢
      omega
    rw [atPayload,step,ready.stride,index,
      replayEdits_physicalChildCell_add s.machine (3*(i+2)+1) (3*(parents.length+edges.length)),ready.width]
    ring
  · intro j selected
    have subset : ([38,40,41,57,58,59,61] : List ℕ).Sublist [38,40,41,57,58,59,61,63] := by decide
    exact keep j (subset.subset selected)

private theorem schedulerReplay_prepareErase (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+38
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = erase ∧ t.machine.halted = false ∧
    t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧ t.machine.nr 60 = frameRecordCount rest ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let i := rows.length-frameRecordCount (.eraseEdge key id::rest)
  obtain ⟨fuel,decodes⟩ := replayDecodedHead ready
  obtain ⟨edge,row,tag,edgeKey,edgeId⟩ := (decodeEdits_frame_at decodes).2
  have count : 0 < s.machine.nr 60 := by
    rw [ready.count]
    exact (Nat.zero_le _).trans_lt (frameRecordCount_positive (.eraseEdge key id) rest)
  have zero : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) edge.u) = 0 := by
    rwa [ready.width,ready.offset,edgeKey]
  have last : i+1 = rows.length-frameRecordCount rest := by
    have bounded := replayEdits_pieceEditRecords_sum_of_decode decodes
    rw [List.length_drop] at bounded
    change frameRecordCount (.eraseEdge key id::rest) = _ at bounded
    have inside : 1+frameRecordCount rest ≤ rows.length := bounded.trans_le (Nat.sub_le _ _)
    change rows.length-(1+frameRecordCount rest)+1 = rows.length-frameRecordCount rest
    omega
  have got := schedulerReplay_eraseHeader_online pre post publish erase birth childPC i n m T ε G S ω s
    ready.pc ready.live ready.running count ready.cursor (by rw [ready.stride,ready.width])
    (by rwa [ready.buffer]) tag
  dsimp only at got
  rw [zero,if_pos rfl,ready.width] at got
  simp only [Nat.lt_irrefl,false_and,if_false] at got
  obtain ⟨work,arrived,live,keyAt,idAt,remaining,cursor,nat,real,keep⟩ := got
  refine ⟨work,arrived,live,keyAt.trans edgeKey,idAt.trans edgeId,
    by rw [remaining,ready.count]; simp [frameRecordCount,pieceEditRecords],by rwa [last] at cursor,nat,real,?_⟩
  intro j selected
  have subset : ([1,2,12,38,41,56,57,58,59,61] : List ℕ).Sublist [1,2,12,38,41,56,57,58,59,61,63] := by decide
  exact keep j (subset.subset selected)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_replay_edit_specifications :
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.remove key::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.remove key::rest)),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+56,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
      (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
      t.machine.nm = (if lastRemovalRank key (.remove key::rest) = frameRecordCount (.remove key::rest) then
        Function.update s.machine.nm (frameRemovalAddress bits floor key) 0 else s.machine.nm) ∧
      t.machine.rm = s.machine.rm ∧ t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
      t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.create key parents edges::rest))
    (later : PieceEdit.remove key ∈ rest),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 8*bits+62
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
    (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+48
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = birth ∧ t.machine.halted = false ∧
    SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = root ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
    t.machine.nr 12 = 2*2^bits ∧
    t.machine.nr 28 + (parents.length+edges.length)*(3*t.machine.nr 12) =
      physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+38
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = erase ∧ t.machine.halted = false ∧
    t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧ t.machine.nr 60 = frameRecordCount rest ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  ⟨@schedulerReplay_remove, @schedulerReplay_transientBirth, @schedulerReplay_prepareBirth, @schedulerReplay_prepareErase⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1350000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch

private theorem retirementLoop_ledgerCycle_first : (∀ (mem : ℕ → ℕ) (stride head : ℕ) (nodes : List ℕ)
    (cycle : LedgerCycle mem stride head nodes),
    mem (head+stride) = nodes.headD head) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem retirementLoop_ledgerRowAddress_lt_row : (∀ {b offset slot i j : ℕ} (h : i < j),
    ledgerRowAddress b offset slot i 0 < ledgerRowAddress b offset slot j 0) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem SchedulerLedgerContents.erase_ready : (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (fits : slot < 2^s.nr 2)
    (present : (row slot index).isSome = true)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (room : 3*s.nm 0 < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2),
    ∃ position, SchedulerEraseRow s position) :=
  scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem PackedLedgerFrame.erase : (∀ {s t : ArithmeticState} {position : ℕ}
    (ready : SchedulerEraseRow s position)
    (physical : let p := s.nr 44
      let d := s.nr 41
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let tail := s.nm (owner (s.nm 0))
      let next := s.nm (p+d)
      let prev := s.nm (p+d+d)
      let positions := Function.update (Function.update (Function.update s.nm (owner (position+1)) tail)
        tail (position+1)) p 0
      let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
      ∀ a, 3*s.nm 0 < a → t.nm a = writes a ∧ t.rm a = s.rm a),
    PackedLedgerFrame s t (s.nm 0)) :=
  scheduler_ledger_invariant_specifications.2.2.2.1

private theorem PackedLedgerFrame.unchanged : (∀ {s t : ArithmeticState} {height : ℕ}
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    PackedLedgerFrame s t height) :=
  scheduler_ledger_invariant_specifications.1

private theorem PackedLedgerFrame.trans : (∀ {s t u : ArithmeticState} {old new : ℕ}
    (first : PackedLedgerFrame s t old) (next : PackedLedgerFrame t u new)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56),
    PackedLedgerFrame s u (max old new)) :=
  scheduler_ledger_invariant_specifications.2.1

private theorem PackedLedgerFrame.weaken : (∀ {s t : ArithmeticState} {old new : ℕ}
    (frame : PackedLedgerFrame s t old) (h : old ≤ new),
    PackedLedgerFrame s t new) :=
  scheduler_ledger_invariant_specifications.2.2.1









private theorem schedulerRetire_first (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (rows : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (slot index : ℕ) (rest : List ℕ)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (roomSlots : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (head : s.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0)
    (first : nodes slot = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot (index+1) 0::rest)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56) :
    let ticks := 8*s.machine.nr 2+75
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length ∧ t.machine.halted = false ∧ t.machine.nm 0 = s.machine.nm 0-1 ∧
    SchedulerLedgerContents t.machine (ledgerEraseRow rows slot index) (Function.update nodes slot rest) ∧
    PackedLedgerFrame s.machine t.machine (s.machine.nm 0) ∧
    (∀ j, j ∈ ([1,2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j) := by
  let h := s.machine.nr 45
  let link := h+s.machine.nr 41
  let node := s.machine.nm link
  let victim := ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot (index+1) 0
  let u := {s.machine with nr := Function.update (Function.update s.machine.nr 46 link) 44 node}
  obtain ⟨unique,cycle,members,_⟩ := book.ring slot allocated.1 allocated.2
  have candidate : node = victim := by
    have atHead := retirementLoop_ledgerCycle_first _ _ _ _ cycle
    rwa [first,← head,← stride] at atHead
  have above : h < node := by
    rw [candidate,show h = _ from head]
    exact retirementLoop_ledgerRowAddress_lt_row (by omega)
  have present : (rows slot index).isSome = true := (members index).mp (by rw [first]; simp)
  have bookU : SchedulerLedgerContents u rows nodes := ⟨book.positions,book.rows,book.owners,book.ring⟩
  obtain ⟨pos,ready⟩ := bookU.erase_ready slot index allocated (allocated.2.trans_le roomSlots) present candidate room stride
  have run := schedulerRetireLoop_row P pre post dispatch n m T ε G S ω s pos layout pc live running above ready
  dsimp only at run ⊢
  obtain ⟨status,target,alive,count,output,banks,packed,keep⟩ := run
  have changed := bookU.erase_physical slot index pos allocated roomSlots present candidate ready
    (keep 2 (by decide)) (keep 56 (by decide)) (keep 59 (by decide)) count output packed
    (fun a high => banks a (room.trans_le high))
  have removed : (nodes slot).erase (u.nr 44) = rest := by
    change (nodes slot).erase node = rest
    have ordered : nodes slot = victim::rest := first
    rw [candidate,ordered,List.erase_cons_head]
  rw [removed] at changed
  have localFrame := PackedLedgerFrame.erase (s := u) ready banks
  exact ⟨status,target,alive,count,changed,
    ⟨localFrame.arrays,localFrame.child,localFrame.log,localFrame.coordinator⟩,keep⟩

private theorem schedulerRetire_all (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (slot : ℕ) (suffix : List ℕ) (s : InteractionState) (rows : ℕ → ℕ → Option Edge)
    (nodes : ℕ → List ℕ) (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (roomSlots : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (head : s.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0)
    (ring : nodes slot = suffix) (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56) :
    let ticks := 5+suffix.length*(8*s.machine.nr 2+75)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧
    SchedulerLedgerContents t.machine (Function.update rows slot (fun _ => none)) (Function.update nodes slot []) ∧
    PackedLedgerFrame s.machine t.machine (s.machine.nm 0) ∧ t.machine.nm 0 ≤ s.machine.nm 0 ∧
    (∀ j, j ∈ ([2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j) := by
  let run := onlineStep P n m 0 T ε G false S ω
  induction suffix generalizing s rows nodes with
  | nil =>
    have headLink := retirementLoop_ledgerCycle_first _ _ _ _ (book.ring slot allocated.1 allocated.2).2.1
    rw [ring,← head,← stride] at headLink
    have result := schedulerRetireLoop_end P pre post dispatch n m T ε G S ω s layout pc live running headLink
    dsimp only at result ⊢
    have rowsEmpty : rows slot = fun _ => none := by
      funext i
      have membership := (book.ring slot allocated.1 allocated.2).2.2.1 i
      rw [ring] at membership
      cases e : rows slot i <;> simp_all
    have rowsSame : Function.update rows slot (fun _ => none) = rows := by rw [← rowsEmpty,Function.update_eq_self]
    have nodesSame : Function.update nodes slot [] = nodes := by rw [← ring,Function.update_eq_self]
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]
    rw [result,rowsSame,nodesSame]
    refine ⟨rfl,rfl,live,by simp,⟨book.positions,book.rows,book.owners,book.ring⟩,
      PackedLedgerFrame.unchanged rfl rfl,le_rfl,?_⟩
    intro j safe
    let retained : List ℕ := [2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63]
    have inRetained : j ∈ retained := safe
    have outside : j ≠ 1 ∧ j ≠ 44 ∧ j ≠ 46 := by
      exact ⟨fun h => (by decide : 1 ∉ retained) (h ▸ inRetained),
        fun h => (by decide : 44 ∉ retained) (h ▸ inRetained),
        fun h => (by decide : 46 ∉ retained) (h ▸ inRetained)⟩
    simp [outside.1,outside.2.1,outside.2.2]
  | cons node rest ih =>
    obtain ⟨index,address⟩ := (book.ring slot allocated.1 allocated.2).2.2.2 node (by rw [ring]; simp)
    have first : nodes slot = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot (index+1) 0::rest := by
      rw [ring,address]
    obtain ⟨status,atLoop,alwaysLive,count,newBook,frame,keep⟩ := schedulerRetire_first P pre post dispatch n m T ε G S ω
      s rows nodes slot index rest layout pc live running book allocated roomSlots head first stride room
    let ticks := 8*s.machine.nr 2+75
    let q := run^[ticks] s
    have qBits : q.machine.nr 2 = s.machine.nr 2 := keep 2 (by decide)
    have qFloor : q.machine.nr 56 = s.machine.nr 56 := keep 56 (by decide)
    have qNext : q.machine.nr 59 = s.machine.nr 59 := keep 59 (by decide)
    have qHead : q.machine.nr 45 = ledgerRowAddress (q.machine.nr 2) (q.machine.nr 56) slot 0 0 := by
      rw [keep 45 (by decide),qBits,qFloor,head]
    have qRunning : q.done = false := (congrArg InteractionState.done status).trans running
    have qCount : q.machine.nm 0 ≤ s.machine.nm 0 :=
      (show q.machine.nm 0 = s.machine.nm 0-1 from count).trans_le (Nat.sub_le _ _)
    have qRoom : 3*q.machine.nm 0 < q.machine.nr 56 := by
      rw [qFloor]
      exact (Nat.mul_le_mul_left 3 qCount).trans_lt room
    have tail := ih q (ledgerEraseRow rows slot index) (Function.update nodes slot rest)
      atLoop alwaysLive qRunning newBook (by rwa [qNext]) (by rwa [qNext,qBits]) qHead (by simp)
      (by rwa [keep 41 (by decide),qBits]) qRoom
    rw [qBits] at tail
    obtain ⟨tailStatus,finished,alive,root,empty,tailFrame,tailCount,tailKeep⟩ := tail
    have rowOverwrite :
        Function.update (ledgerEraseRow rows slot index) slot (fun _ => none) =
          Function.update rows slot (fun _ => none) := by simp [ledgerEraseRow,Function.update_idem]
    rw [rowOverwrite,Function.update_idem] at empty
    dsimp only
    rw [show 5+(node::rest).length*(8*s.machine.nr 2+75) = (5+rest.length*ticks)+ticks by
      simp [ticks,Nat.succ_mul,Nat.add_assoc],Function.iterate_add_apply run]
    refine ⟨by simpa [Nat.add_assoc] using administrative_work status tailStatus,finished,alive,root,empty,
      (frame.trans tailFrame qBits qFloor).weaken (max_le le_rfl qCount),tailCount.trans qCount,?_⟩
    intro j safe
    exact (tailKeep j safe).trans (keep j (List.mem_cons_of_mem _ safe))

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch

private theorem AdaptiveRefresh.Main.Reduction.scheduler_retirement_loop_specifications :
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (rows : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (slot index : ℕ) (rest : List ℕ)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (roomSlots : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (head : s.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0)
    (first : nodes slot = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot (index+1) 0::rest)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56),
    let ticks := 8*s.machine.nr 2+75
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length ∧ t.machine.halted = false ∧ t.machine.nm 0 = s.machine.nm 0-1 ∧
    SchedulerLedgerContents t.machine (ledgerEraseRow rows slot index) (Function.update nodes slot rest) ∧
    PackedLedgerFrame s.machine t.machine (s.machine.nm 0) ∧
    (∀ j, j ∈ ([1,2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (slot : ℕ) (suffix : List ℕ) (s : InteractionState) (rows : ℕ → ℕ → Option Edge)
    (nodes : ℕ → List ℕ) (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (roomSlots : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (head : s.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0)
    (ring : nodes slot = suffix) (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56),
    let ticks := 5+suffix.length*(8*s.machine.nr 2+75)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧
    SchedulerLedgerContents t.machine (Function.update rows slot (fun _ => none)) (Function.update nodes slot []) ∧
    PackedLedgerFrame s.machine t.machine (s.machine.nm 0) ∧ t.machine.nm 0 ≤ s.machine.nm 0 ∧
    (∀ j, j ∈ ([2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) :=
  ⟨@schedulerRetire_first,@schedulerRetire_all⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization



private theorem schedulerPrepass_erase_online : (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 1),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let t := (onlineStep P n m 0 T ε G false S ω)^[18] s
    t = {s with machine := t.machine,work := s.work+18} ∧ t.machine.pc = pre.length ∧
    t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.1

private theorem schedulerPrepass_birth_online : (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e dims : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 2)
    (dimensions : (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 4*s.machine.nr 2+41
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧ t.machine.halted = false ∧
    t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)+(dims.id+dims.u)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 12 = s.machine.nr 12 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.2.2.1

private theorem schedulerPrepass_finish_online : (∀ (pre post : OnlineProgram) (retire replay childPC n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+25
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = replay ∧ t.machine.halted = false ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) :=
  scheduler_first_replay_specifications.{0, 0, 0}.2.1











private theorem bernsteinGuardedBlock_transfer : (∀ (pre code post : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : (ℕ → ℝ)) (s : InteractionState) (ticks : ℕ),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let installed := onlineStep (pre++code++post) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      ∀ i < ticks, let q := installed^[i] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1



private theorem administrativePasses_pieceEditRecords_sum_of_decode : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2







private theorem schedulerReplay_calibration_instruction : (∀ (base finish erase birth : ℕ),
    ∀ op ∈ schedulerFrameReplayCode base finish erase birth, SchedulerCalibrationInstruction op) :=
  scheduler_calibration_specifications.2.2.2.2.2.2.2.2.1

private theorem schedulerGuarded_calibration : (∀ {P pre block post : OnlineProgram}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre ++ block ++ post)
    (checked : ∀ inst ∈ block, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op)
    (running : ((onlineStep (bernsteinGuardedBlock pre.length block) n m 0 T ε G false S ω)^[ticks] s).done = false)
    (live : ((onlineStep (bernsteinGuardedBlock pre.length block) n m 0 T ε G false S ω)^[ticks] s).machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) :=
  scheduler_calibration_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem schedulerPadded_calibration : (∀ {P pre post : OnlineProgram} {code : ℕ → OnlineProgram}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre ++ code pre.length ++ post)
    (checked : ∀ inst ∈ code pre.length, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op)
    (running : s.done = false)
    (localRun : ∀ padding : OnlineProgram, padding.length = pre.length →
      let q := (onlineStep (padding ++ code padding.length) n m 0 T ε G false S ω)^[ticks] s
      q = {s with machine := q.machine, work := s.work+ticks} ∧ q.machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) :=
  scheduler_calibration_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem schedulerPrepass_padded_calibration : (∀ {P pre post : OnlineProgram} {retire replay n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post)
    (running : s.done = false)
    (localRun : ∀ padding : OnlineProgram, padding.length = pre.length →
      let q := (onlineStep (padding ++ (schedulerFramePrepassCode padding.length retire replay).map .core)
        n m 0 T ε G false S ω)^[ticks] s
      q = {s with machine := q.machine, work := s.work+ticks} ∧ q.machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) :=
  scheduler_calibration_specifications.2.2.2.2.2.2.2.2.2.2.2.2



private theorem advanceFrameReplay_suffix : (∀ (edit : PieceEdit) (rest : List PieceEdit) (batches : List PieceBatch),
    advanceFrameReplay ⟨frameRecordCount (edit::rest), fun key => lastRemovalRank key (edit::rest), batches⟩ edit =
      ⟨frameRecordCount rest, fun key => lastRemovalRank key rest,
        match edit with
        | .remove _ => batches
        | .eraseEdge key _ | .create key _ _ =>
          if wasRemoved rest key then batches else advancePieceBatches batches edit⟩) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.1

private theorem wasRemoved_iff : (∀ (edits : List PieceEdit) (key : ℕ),
    wasRemoved edits key = true ↔ PieceEdit.remove key ∈ edits) :=
  scheduler_frame_normalization_specifications.1







private theorem schedulerPrepass_other (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (tracker : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (notRemoval : ∀ key, edit ≠ .remove key)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows tracker (edit::rest) s) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ 4*bits+41,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameScan tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot ∧
        next.pieces.nodes = ready.pieces.nodes) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine := by
  let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
  let f := onlineStep P n m 0 T ε G false S ω
  let cursor := ready.cursor
  let i := rows.length-frameRecordCount (edit::rest)
  obtain ⟨fuel,decodes⟩ := replayDecodedHead cursor
  have fields := (decodeEdits_frame_at decodes).2
  have more : 0 < s.machine.nr 60 := by
    rw [cursor.count]
    exact (Nat.zero_le _).trans_lt (frameRecordCount_positive edit rest)
  have stride : s.machine.nr 12 = 2*2^s.machine.nr 2 := by rw [cursor.stride,cursor.width]
  have handled {t : InteractionState} {ticks : ℕ}
      (status : t = {s with machine := t.machine,work := s.work+ticks})
      (pos : t.machine.pc = pre.length) (alive : t.machine.halted = false)
      (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
      (floorAt : t.machine.nr 56 = s.machine.nr 56) (stepSize : t.machine.nr 12 = s.machine.nr 12)
      (remaining : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
      (next : t.machine.nr 28 = physicalChildCell s.machine (3*(i+pieceEditRecords edit)+1))
      (nat : t.machine.nm = s.machine.nm) (real : t.machine.rm = s.machine.rm)
      (metadataBound : t.machine.nr 57 = s.machine.nr 57) (alloc : t.machine.nr 59 = s.machine.nr 59) :
      ∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameScan tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot ∧
        next.pieces.nodes = ready.pieces.nodes := by
    have buffer : readOutput (activeChildState t.machine childPC) = rows := by
      rw [← cursor.buffer]
      simp [readOutput,activeChildState,contextBankView,slot,width,floorAt,nat,real]
    obtain ⟨world, worldSlot, worldPaused, _, worldNodes, _⟩ :=
      scheduler_root_ledger_frame_specification.2.2 ready.pieces nat real width floorAt metadataBound alloc
    have same : (advanceFrameScan tracker edit).batches = tracker.batches := by
      cases edit with
      | remove key => exact (notRemoval key rfl).elim
      | eraseEdge _ _ => rfl
      | create _ _ _ => rfl
    let saved : SchedulerLiveLedger regs (advanceFrameScan tracker edit).batches t.machine := same.symm ▸ world
    refine ⟨⟨frameCursor_advance cursor pos alive ((congrArg InteractionState.done status).trans cursor.running)
      buffer slot width floorAt stepSize remaining next,?_,?_,saved⟩,?_⟩
    · cases edit with
      | remove key => exact (notRemoval key rfl).elim
      | eraseEdge key id =>
        change tracker.remaining-1 = frameRecordCount rest
        rw [ready.remaining]
        simp [frameRecordCount,pieceEditRecords]
      | create key parents edges =>
        change tracker.remaining-pieceEditRecords (.create key parents edges) = frameRecordCount rest
        rw [ready.remaining]
        simp only [frameRecordCount,List.map_cons,List.sum_cons,Nat.add_sub_cancel_left]
    · intro k
      rw [nat]
      cases edit with
      | remove key => exact (notRemoval key rfl).elim
      | eraseEdge _ _ => exact ready.table k
      | create _ _ _ => exact ready.table k
    · obtain ⟨pause, slotAt, nodes⟩ := liveLedger_cast_fields same.symm world
      exact ⟨pause.trans worldPaused,slotAt.trans worldSlot,nodes.trans worldNodes⟩
  cases edit with
  | remove key => exact (notRemoval key rfl).elim
  | eraseEdge key id =>
    obtain ⟨e,row,tag,_,_⟩ := fields
    obtain ⟨state,pos,live,count,next,nat,real,keep⟩ := schedulerPrepass_erase_online pre post retire replay childPC i
      n m T ε G S ω s cursor.pc cursor.live cursor.running more cursor.cursor stride (by rwa [cursor.buffer]) tag
    have calibrated := schedulerPrepass_padded_calibration (pre := pre) (post := post) (retire := retire)
      (replay := replay) (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω) (ticks := 18)
      rfl cursor.running (by
        intro padding length
        have localRun := schedulerPrepass_erase_online padding [] retire replay childPC i n m T ε G S ω s
          (cursor.pc.trans length.symm) cursor.live cursor.running more cursor.cursor stride
          (by rwa [cursor.buffer]) tag
        simpa only [List.append_nil] using And.intro localRun.1 localRun.2.2.1)
    exact ⟨18,by omega,handled state pos live (keep 1 (by decide)) (keep 2 (by decide))
      (keep 56 (by decide)) (keep 12 (by decide)) count next nat real (keep 57 (by decide)) (keep 59 (by decide)),
      state,SchedulerAdministrativeFrame.of_unchanged (keep 2 (by decide)) (keep 56 (by decide))
        (keep 59 (by decide)) (keep 57 (by decide)) (keep 41 (by decide)) (keep 63 (by decide)) (keep 58 (by decide))
        nat real calibrated⟩
  | create key parents edges =>
    obtain ⟨e,dims,row,dimensions,tag,_,parentCount,edgeCount⟩ := fields
    obtain ⟨state,pos,live,count,next,nat,real,slot,width,size,floorAt,metadataBound,alloc,logAt,tagAt,baseAt⟩ :=
      schedulerPrepass_birth_online pre post retire replay childPC i n m T ε G S ω s cursor.pc cursor.live cursor.running
        more cursor.cursor stride (by rwa [cursor.buffer]) tag (by rwa [cursor.buffer])
    have calibrated := schedulerPrepass_padded_calibration (pre := pre) (post := post) (retire := retire)
      (replay := replay) (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω)
      (ticks := 4*s.machine.nr 2+41) rfl cursor.running (by
        intro padding length
        have localRun := schedulerPrepass_birth_online padding [] retire replay childPC i n m T ε G S ω s
          (cursor.pc.trans length.symm) cursor.live cursor.running more cursor.cursor stride
          (by rwa [cursor.buffer]) tag (by rwa [cursor.buffer])
        simpa only [List.append_nil] using And.intro localRun.1 localRun.2.2.1)
    refine ⟨4*s.machine.nr 2+41,by rw [cursor.width],?_,state,
      SchedulerAdministrativeFrame.of_unchanged width floorAt alloc metadataBound logAt tagAt baseAt nat real calibrated⟩
    apply handled state pos live slot width floorAt size _ _ nat real metadataBound alloc
    · rw [count,parentCount,edgeCount,pieceEditRecords]; omega
    · rw [next,parentCount,edgeCount,pieceEditRecords]
      rw [show 3*(i+(2+parents.length+edges.length))+1 = (3*(i+2)+1)+3*(parents.length+edges.length) by omega,
        contextCell_add s.machine (3*(i+2)+1) (3*(parents.length+edges.length))]
      ring

private theorem schedulerPrepass_restart (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (rows : Graph) (edits : List PieceEdit) (ranks : ℕ → ℕ) (pieces : List PieceBatch) (s : InteractionState)
    (decode : decodeEdits rows.length rows = some edits)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows ⟨0,ranks,pieces⟩ [] s) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*bits+25
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    (∃ next : SchedulerPassInvariant regs replay childPC bits root floor rows ⟨frameRecordCount edits,ranks,pieces⟩ edits t,
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
    t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine := by
  let cursor := ready.cursor
  have reopened := schedulerPrepass_finish_online pre post retire replay childPC n m T ε G S ω s
    cursor.pc cursor.live cursor.running cursor.count
  dsimp only at reopened
  rw [cursor.width] at reopened
  obtain ⟨state,pos,live,count,rewound,stride,nat,real,slot,width,floorAt,metadataBound,alloc,logAt,tagAt,baseAt⟩ := reopened
  have widthAt : _ = s.machine.nr 2 := width.trans cursor.width.symm
  have calibration := schedulerPrepass_padded_calibration (pre := pre) (post := post) (retire := retire)
    (replay := replay) (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω)
    (ticks := 8*s.machine.nr 2+25) rfl cursor.running (by
      intro padding length
      have localRun := schedulerPrepass_finish_online padding [] retire replay childPC n m T ε G S ω s
        (cursor.pc.trans length.symm) cursor.live cursor.running cursor.count
      simpa only [List.append_nil] using And.intro localRun.1 localRun.2.2.1)
  rw [cursor.width] at calibration
  let t := (onlineStep (pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post)
    n m 0 T ε G false S ω)^[8*bits+25] s
  have tNat : t.machine.nm = s.machine.nm := nat
  have tReal : t.machine.rm = s.machine.rm := real
  have tSlot : t.machine.nr 1 = s.machine.nr 1 := slot
  have tWidth : t.machine.nr 2 = s.machine.nr 2 := widthAt
  have tFloor : t.machine.nr 56 = s.machine.nr 56 := floorAt
  have length : frameRecordCount edits = rows.length := administrativePasses_pieceEditRecords_sum_of_decode decode
  obtain ⟨world, worldSlot, worldPaused, _, _, _⟩ :=
    scheduler_root_ledger_frame_specification.2.2 ready.pieces nat real widthAt floorAt metadataBound alloc
  refine ⟨⟨SchedulerPassInvariant.mk
    ⟨pos,live,(congrArg InteractionState.done state).trans cursor.running,?_,slot.trans cursor.slot,
      width,floorAt.trans cursor.offset,stride,?_,?_,?_⟩ rfl ?_
      world,worldPaused,worldSlot⟩,
    state,SchedulerAdministrativeFrame.of_unchanged widthAt floorAt alloc metadataBound logAt tagAt baseAt nat real calibration⟩
  · rw [← cursor.buffer]
    change readOutput (activeChildState t.machine childPC) = _
    simp only [readOutput,activeChildState,contextBankView,tNat,tReal,tSlot,tWidth,tFloor]
  · rw [count,cursor.buffer,length]
  · rw [rewound,length,Nat.sub_self]
    change physicalChildCell s.machine 1 = physicalChildCell t.machine 1
    simp only [physicalChildCell,tSlot,tWidth,tFloor]
  · exact ⟨rows.length,by rwa [length,Nat.sub_self,List.drop_zero]⟩
  · intro k
    rw [nat]
    exact ready.table k

private theorem schedulerReplay_skip (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (tracker : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows tracker (edit::rest) s)
    (ranks : tracker.ranks = fun k => lastRemovalRank k (edit::rest))
    (skip : match edit with
      | .remove _ => True
      | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest)
    (active : 0 < root) (fits : root < 2^bits)
    (space : 3*s.machine.nm 0 < floor)
    (metadataBound : ∀ b ∈ tracker.batches, metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ floor) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+62,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameReplay tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
      (advanceFrameReplay tracker edit).ranks = (fun k => lastRemovalRank k rest) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine := by
  let cursor := ready.cursor
  let code := fun base => (schedulerFrameReplayCode base publish erase birth).map OnlineInstruction.core
  have checked (inst : OnlineInstruction) (member : inst ∈ code pre.length) :
      ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op := by
    obtain ⟨op,found,rfl⟩ := List.mem_map.mp member
    exact ⟨op,rfl,schedulerReplay_calibration_instruction pre.length publish erase birth op found⟩
  have trackerExact : tracker = ⟨frameRecordCount (edit::rest),(fun k => lastRemovalRank k (edit::rest)),tracker.batches⟩ := by
    cases tracker
    simp_all only [FrameScanState.mk.injEq,true_and,and_true]
    exact ⟨ready.remaining,ranks⟩
  have ranksNext : (advanceFrameReplay tracker edit).ranks = fun k => lastRemovalRank k rest := by
    rw [trackerExact,advanceFrameReplay_suffix]
  have oldMarks (k : ℕ) : s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (edit::rest) := by
    rw [ready.table k,ranks]
  have remaining : (advanceFrameReplay tracker edit).remaining = frameRecordCount rest := by
    rw [trackerExact,advanceFrameReplay_suffix]
  have same : (advanceFrameReplay tracker edit).batches = tracker.batches := by
    rw [trackerExact,advanceFrameReplay_suffix]
    cases edit with
    | remove key => rfl
    | create key parents edges =>
      simp only [(wasRemoved_iff rest key).mpr skip,if_true]
    | eraseEdge key id =>
      simp only [(wasRemoved_iff rest key).mpr skip,if_true]
  have complete {t : InteractionState} (atNext : SchedulerFrameCursor pre.length childPC bits root floor rows rest t)
      (table : ∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest)
      (world : SchedulerLiveLedger regs tracker.batches t.machine)
      (paused : world.paused = ready.pieces.paused) (slot : world.slot = ready.pieces.slot) :
      ∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameReplay tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot := by
    let ledger : SchedulerLiveLedger regs (advanceFrameReplay tracker edit).batches t.machine := same.symm ▸ world
    refine ⟨⟨atNext,remaining,fun k => by rw [ranksNext]; exact table k,ledger⟩,?_⟩
    change ledger.paused = _ ∧ ledger.slot = _
    obtain ⟨pausedSame,slotSame,_⟩ := liveLedger_cast_fields same.symm world
    exact ⟨pausedSame.trans paused,slotSame.trans slot⟩
  cases edit with
  | remove key =>
    let padding := List.replicate pre.length (OnlineInstruction.core .halt)
    have prefixLength : padding.length = pre.length := List.length_replicate
    have run := schedulerReplay_remove padding [] publish erase birth childPC bits root floor n m T ε G S ω rows
      active fits key rest s (by simpa only [prefixLength] using cursor) oldMarks
    dsimp only at run
    rw [prefixLength,List.append_nil] at run
    obtain ⟨ticks,cost,status,atNext,table,nat,real,ms,ns,logAt,tagAt,baseAt⟩ := run
    have sameRun := bernsteinGuardedBlock_transfer pre (code pre.length) post n m T ε G S ω s ticks
      atNext.running atNext.live
    have frame := schedulerGuarded_calibration (pre := pre) (post := post) rfl checked atNext.running atNext.live
    have endpoint := sameRun.1 ticks le_rfl
    simp only [bernsteinGuardedBlock] at endpoint
    rw [← endpoint] at status atNext table nat real ms ns logAt tagAt baseAt
    have width := atNext.width.trans cursor.width.symm
    have offset := atNext.offset.trans cursor.offset.symm
    refine ⟨ticks,by omega,?_,ranksNext,status,?_⟩
    · split at nat
      · obtain ⟨world, worldSlot, worldPaused, _, _, _⟩ :=
          scheduler_root_ledger_frame_specification.2.1 ready.pieces key 0 (by simpa only [cursor.width,cursor.offset] using nat)
          real width offset ns ms (by rwa [cursor.offset]) (by
            intro b hb
            rw [cursor.offset]
            exact metadataBound b hb)
        exact complete atNext table world worldPaused worldSlot
      · obtain ⟨world, worldSlot, worldPaused, _, _, _⟩ :=
          scheduler_root_ledger_frame_specification.2.2 ready.pieces nat real width offset ms ns
        exact complete atNext table world worldPaused worldSlot
    · split at nat
      · exact SchedulerAdministrativeFrame.mark key 0 width offset ns ms logAt tagAt baseAt
          (by simpa only [cursor.width,cursor.offset] using nat) real frame
      · exact SchedulerAdministrativeFrame.of_unchanged width offset ns ms logAt tagAt baseAt nat real frame
  | create key parents edges =>
    obtain ⟨status,atNext,table,nat,real,ms,ns,logAt,tagAt,baseAt⟩ :=
      schedulerReplay_transientBirth pre post publish erase birth childPC bits root floor n m T ε G S ω rows
        key parents edges rest s cursor oldMarks skip
    have width := atNext.width.trans cursor.width.symm
    have offset := atNext.offset.trans cursor.offset.symm
    have frame := schedulerPadded_calibration (pre := pre) (post := post) (code := code)
      (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω) (ticks := 8*bits+62)
      rfl checked cursor.running (by
        intro padding length
        have localRun := schedulerReplay_transientBirth padding [] publish erase birth childPC bits root floor
          n m T ε G S ω rows key parents edges rest s (by simpa only [length] using cursor)
          oldMarks skip
        simpa only [List.append_nil] using And.intro localRun.1 localRun.2.1.live)
    obtain ⟨world, worldSlot, worldPaused, _, _, _⟩ :=
      scheduler_root_ledger_frame_specification.2.2 ready.pieces nat real width offset ms ns
    exact ⟨8*bits+62,le_rfl,complete atNext table world worldPaused worldSlot,ranksNext,status,
      SchedulerAdministrativeFrame.of_unchanged width offset ns ms logAt tagAt baseAt nat real frame⟩
  | eraseEdge key id =>
    let i := rows.length-frameRecordCount (.eraseEdge key id::rest)
    obtain ⟨fuel,decodes⟩ := replayDecodedHead cursor
    obtain ⟨edge,row,tag,ekey,eid⟩ := (decodeEdits_frame_at decodes).2
    have more : 0 < s.machine.nr 60 := by
      rw [cursor.count]
      exact (Nat.zero_le _).trans_lt (frameRecordCount_positive (.eraseEdge key id) rest)
    have tails (k : ℕ) : lastRemovalRank k (.eraseEdge key id::rest) = lastRemovalRank k rest :=
      congrFun (lastRemovalRank_replay_step (.eraseEdge key id) rest) k
    have marked : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) edge.u) =
        lastRemovalRank key rest := by rw [cursor.width,cursor.offset,ekey,oldMarks,tails]
    have nonzero : lastRemovalRank key rest ≠ 0 := fun h => (lastRemovalRank_eq_zero _ _).mp h skip
    have below : lastRemovalRank key rest < s.machine.nr 60 := by
      rw [cursor.count]
      exact (lastRemovalRank_le key rest).trans_lt (frameRecordCount_positive (.eraseEdge key id) rest)
    have gone := schedulerReplay_eraseHeader_online pre post publish erase birth childPC i n m T ε G S ω s
      cursor.pc cursor.live cursor.running more cursor.cursor (by rw [cursor.stride,cursor.width])
      (by rwa [cursor.buffer]) tag
    dsimp only at gone
    rw [marked,if_neg nonzero,cursor.width,if_pos ⟨Nat.pos_of_ne_zero nonzero,below⟩] at gone
    obtain ⟨status,returned,alive,_,_,count,next,nat,real,kept⟩ := gone
    let P := pre ++ code pre.length ++ post
    let t := (onlineStep P n m 0 T ε G false S ω)^[4*bits+39] s
    have natAt : t.machine.nm = s.machine.nm := nat
    have realAt : t.machine.rm = s.machine.rm := real
    have slotAt : t.machine.nr 1 = s.machine.nr 1 := kept 1 (by decide)
    have widthAt : t.machine.nr 2 = s.machine.nr 2 := kept 2 (by decide)
    have offsetAt : t.machine.nr 56 = s.machine.nr 56 := kept 56 (by decide)
    have sameBuffer : readOutput (activeChildState t.machine childPC) = rows := by
      rw [← cursor.buffer]
      simp only [readOutput,activeChildState,contextBankView,natAt,realAt,slotAt,widthAt,offsetAt]
    have atNext := frameCursor_advance cursor returned alive ((congrArg InteractionState.done status).trans cursor.running) sameBuffer
      (kept 1 (by decide)) (kept 2 (by decide)) (kept 56 (by decide)) (kept 12 (by decide)) count next
    have frame := schedulerPadded_calibration (pre := pre) (post := post) (code := code)
      (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω) (ticks := 4*bits+39)
      rfl checked cursor.running (by
        intro padding length
        have localRun := schedulerReplay_eraseHeader_online padding [] publish erase birth childPC i n m T ε G S ω s
          (cursor.pc.trans length.symm) cursor.live cursor.running more cursor.cursor
          (by rw [cursor.stride,cursor.width]) (by rwa [cursor.buffer]) tag
        dsimp only at localRun
        rw [marked,if_neg nonzero,cursor.width] at localRun
        simpa only [List.append_nil] using And.intro localRun.1 localRun.2.2.1)
    obtain ⟨world, worldSlot, worldPaused, _, _, _⟩ :=
      scheduler_root_ledger_frame_specification.2.2 ready.pieces nat real (kept 2 (by decide))
        (kept 56 (by decide)) (kept 57 (by decide)) (kept 59 (by decide))
    refine ⟨4*bits+39,by omega,complete atNext ?_ world worldPaused worldSlot,
      ranksNext,status,SchedulerAdministrativeFrame.of_unchanged (kept 2 (by decide)) (kept 56 (by decide))
        (kept 59 (by decide)) (kept 57 (by decide)) (kept 41 (by decide)) (kept 63 (by decide)) (kept 58 (by decide))
        nat real frame⟩
    intro k
    rw [nat,oldMarks,tails]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_administrative_pass_specifications :
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (tracker : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (notRemoval : ∀ key, edit ≠ .remove key)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows tracker (edit::rest) s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ 4*bits+41,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameScan tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot ∧
        next.pieces.nodes = ready.pieces.nodes) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (rows : Graph) (edits : List PieceEdit) (ranks : ℕ → ℕ) (pieces : List PieceBatch) (s : InteractionState)
    (decode : decodeEdits rows.length rows = some edits)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows ⟨0,ranks,pieces⟩ [] s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*bits+25
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    (∃ next : SchedulerPassInvariant regs replay childPC bits root floor rows ⟨frameRecordCount edits,ranks,pieces⟩ edits t,
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
    t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (tracker : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows tracker (edit::rest) s)
    (ranks : tracker.ranks = fun k => lastRemovalRank k (edit::rest))
    (skip : match edit with
      | .remove _ => True
      | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest)
    (active : 0 < root) (fits : root < 2^bits)
    (space : 3*s.machine.nm 0 < floor)
    (metadataBound : ∀ b ∈ tracker.batches, metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+62,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameReplay tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
      (advanceFrameReplay tracker edit).ranks = (fun k => lastRemovalRank k rest) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine) :=
  ⟨@schedulerPrepass_other, @schedulerPrepass_restart, @schedulerReplay_skip⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

private theorem retirePiece_directoryAddress_injective (s : ArithmeticState) :
    Function.Injective (pieceDirectoryAddress s) :=
  scheduler_directory_specifications.1 s

private theorem retirePiece_ledgerRowPointer_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 2*(4*s.nr 2+6)+9
    let t := (arithmeticStep ledgerRowPointerCode)^[ticks] s
    t.pc = 27 ∧ t.halted = false ∧
      t.nr 4 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 0) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem retirePiece_ledger_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

private theorem readOutput_of_natural_prefix : (∀ {s t : ArithmeticState} (nat : ∀ i ≤ 3*s.nm 0, t.nm i = s.nm i)
    (real : t.rm = s.rm),
    readOutput t = readOutput s) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.1

private theorem retirePiece_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.1

private theorem retirePiece_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

private theorem schedulerAbsoluteCore_run : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) :=
  scheduler_online_block_specifications.1

private theorem schedulerSelectPiece_online : (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerSelectPiece pre.length ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := pieceContextAddress s.machine (s.machine.nr 27)
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+16 ∧ t.machine.halted = false ∧ t.machine.nr 4 = address ∧
      t.machine.nr 26 = s.machine.nm address ∧ t.machine.nr 1 = s.machine.nm address ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      (∀ j, 8 < j → j ≠ 26 → j ≠ 27 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_frame_handler_specifications.2.1



private theorem SchedulerLedgerContents.preserve_coordinator : (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (visible : readOutput t = readOutput s)
    (bank : ∀ i, (i % 8 = 1 ∨ i % 8 = 3) →
      contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i),
    SchedulerLedgerContents t row nodes) :=
  scheduler_ledger_invariant_specifications.2.2.2.2.2.2.1



private theorem schedulerSelectPiece_length (base : ℕ) :
    (schedulerSelectPiece base).length = 16 := rfl

private theorem ledgerRowPointer_length : ledgerRowPointerCode.length = 27 := rfl

private theorem schedulerRetire_prepare (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let ticks := 12*s.machine.nr 2+39
    let dir := pieceContextAddress s.machine (s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+48 ∧ t.machine.halted = false ∧
    t.machine.nr 1 = s.machine.nm dir ∧
    t.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm dir) 0 0 ∧
    t.machine.nm = Function.update s.machine.nm dir 0 ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([2,12,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let f := onlineStep P n m 0 T ε G false S ω
  let base := pre.length
  let select := schedulerSelectPiece base
  let clear : List ArithmeticInstruction := [.natConst 8 0,.natStore 4 8,.natConst 0 0]
  let sentinel : List ArithmeticInstruction := [.natConst 8 0,.natAdd 45 4 8]
  let clearPre := pre ++ select
  let pointerPre := clearPre ++ clear.map OnlineInstruction.core
  let pointer := coreAt pointerPre.length ledgerRowPointerCode
  let sentinelPre := pointerPre ++ pointer
  let final := schedulerRetireLoopCode (base+48) dispatch ++ post
  have clearLength : clearPre.length = base+16 := by simp [clearPre,select,base,schedulerSelectPiece_length]
  have pointerLength : pointerPre.length = base+19 := by simp [pointerPre,clearLength,clear]
  have sentinelLength : sentinelPre.length = base+46 := by
    simp [sentinelPre,pointer,pointerLength,coreAt,ledgerRowPointer_length]
  have shape : P = sentinelPre ++ sentinel.map .core ++ final := by
    rw [layout]
    simp [schedulerRetireCode,sentinelPre,pointer,pointerPre,clearPre,clear,sentinel,select,final,base,
      schedulerSelectPiece_length,ledgerRowPointer_length,coreAt,List.append_assoc,Nat.add_assoc]
  have selectLayout : P = pre ++ schedulerSelectPiece pre.length ++ (clear.map .core++pointer++sentinel.map .core++final) := by
    simpa only [sentinelPre,pointerPre,clearPre,select,base,List.append_assoc] using shape
  let a := 4*s.machine.nr 2+13
  let u := f^[a] s
  obtain ⟨uStatus,uPC,uLive,uAddr,_,uSlot,uNat,uReal,_,uBits,uKeep⟩ := schedulerSelectPiece_online
    P pre (clear.map .core++pointer++sentinel.map .core++final) n m T ε G S ω s selectLayout pc live running
  let dir := pieceContextAddress s.machine (s.machine.nr 27)
  have selectedState : u = {s with machine := u.machine, work := s.work+a} := uStatus
  have selectedRunning : u.done = false := (congrArg InteractionState.done selectedState).trans running
  have selectedLive : u.machine.halted = false := uLive
  have selectedAddress : u.machine.nr 4 = dir := uAddr
  have selectedSlot : u.machine.nr 1 = s.machine.nm dir := uSlot
  have selectedNat : u.machine.nm = s.machine.nm := uNat
  have selected56 : u.machine.nr 56 = s.machine.nr 56 := uKeep 56 (by decide) (by decide) (by decide)
  let regs := Function.update (Function.update u.machine.nr 8 0) 0 0
  let v := {u with
    machine := {u.machine with
      pc := pointerPre.length
      nr := regs
      nm := Function.update s.machine.nm dir 0}
    work := u.work+3}
  have clearLayout : P = clearPre ++ clear.map .core ++ (pointer++sentinel.map .core++final) := by
    simpa only [sentinelPre,pointerPre,List.append_assoc] using shape
  let code := List.replicate clearPre.length ArithmeticInstruction.halt ++ clear
  have fetched (i : ℕ) : code[clearPre.length+i]? = clear[i]? := by
    rw [List.getElem?_append_right (by simp [code]),List.length_replicate,Nat.add_sub_cancel_left]
  have g0 : code[clearPre.length]? = some (.natConst 8 0) := by simpa using (fetched 0).trans (by rfl)
  have g1 : code[clearPre.length+1]? = some (.natStore 4 8) := (fetched 1).trans rfl
  have g2 : code[clearPre.length+2]? = some (.natConst 0 0) := (fetched 2).trans rfl
  have executeClear : (arithmeticStep code)^[3] u.machine = v.machine := by
    have atClear : u.machine.pc = clearPre.length := uPC.trans clearLength.symm
    have endClear : pointerPre.length = clearPre.length+1+1+1 := by omega
    simp [v,regs,arithmeticStep,Function.iterate_succ_apply',atClear,
      selectedLive,g0,g1,g2,selectedAddress,selectedNat,endClear,Nat.add_assoc]
  have cleared := schedulerAbsoluteCore_run clearPre (pointer++sentinel.map .core++final) clear
    n m T ε G S ω u 3 selectedRunning (by change ((arithmeticStep code)^[3] u.machine).halted = false; rw [executeClear]; exact selectedLive)
  dsimp only at cleared
  rw [← clearLayout,show _ = v.machine from executeClear] at cleared
  let start := {v with machine := {v.machine with pc := 0}}
  let b := 2*(4*s.machine.nr 2+6)+9
  have vBits : v.machine.nr 2 = s.machine.nr 2 := uBits
  obtain ⟨atSentinel,pointerLive,address,pointerNat,pointerReal,_,pointerKeep⟩ :=
    retirePiece_ledgerRowPointer_correct start.machine rfl uLive
  rw [show start.machine.nr 2 = s.machine.nr 2 from vBits] at atSentinel pointerLive address pointerNat pointerReal pointerKeep
  have inPointer : {start with machine := shiftPC pointerPre.length start.machine} = v := by
    simp [start,shiftPC,v]
  have pointerLayout : P = embedCoreBlock pointerPre ledgerRowPointerCode (sentinel.map .core++final) := by
    simpa only [sentinelPre,pointer,coreAt,embedCoreBlock,List.append_assoc] using shape
  have read := retirePiece_embedCoreBlock_liveRun pointerPre ledgerRowPointerCode (sentinel.map .core++final)
    n m 0 T ε G false S ω start b selectedRunning pointerLive
  rw [← pointerLayout,inPointer] at read
  let q := f^[b] v
  let node := ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm dir) 0 0
  have qAt : q.machine.pc = sentinelPre.length := by
    rw [show q = _ from read]
    change pointerPre.length+((arithmeticStep ledgerRowPointerCode)^[b] start.machine).pc = sentinelPre.length
    rw [atSentinel,pointerLength,sentinelLength]
  have qAddr : q.machine.nr 4 = node := by
    rw [show q = _ from read]
    change ((arithmeticStep ledgerRowPointerCode)^[b] start.machine).nr 4 = node
    have zeroIndex : start.machine.nr 0 = 0 := by
      change Function.update (Function.update u.machine.nr 8 0) 0 0 0 = 0
      rw [Function.update_self]
    rw [address,show start.machine.nr 56 = s.machine.nr 56 from selected56,
      show start.machine.nr 1 = s.machine.nm dir from selectedSlot,
      zeroIndex]
  have qLive : q.machine.halted = false := by rw [show q = _ from read]; exact pointerLive
  have qNat : q.machine.nm = Function.update s.machine.nm dir 0 := by
    rw [show q = _ from read]
    exact pointerNat
  have qReal : q.machine.rm = s.machine.rm := by rw [show q = _ from read]; exact pointerReal.trans uReal
  let qCode := List.replicate sentinelPre.length ArithmeticInstruction.halt ++ sentinel
  have qFetch (i : ℕ) : qCode[sentinelPre.length+i]? = sentinel[i]? := by
    rw [List.getElem?_append_right (by simp [qCode]),List.length_replicate,Nat.add_sub_cancel_left]
  have q0 : qCode[sentinelPre.length]? = some (.natConst 8 0) := by simpa using (qFetch 0).trans (by rfl)
  have q1 : qCode[sentinelPre.length+1]? = some (.natAdd 45 4 8) := (qFetch 1).trans rfl
  let t := {q with
    machine := {q.machine with
      pc := base+48
      nr := Function.update (Function.update q.machine.nr 8 0) 45 node}
    work := q.work+2}
  have setHead : (arithmeticStep qCode)^[2] q.machine = t.machine := by
    have endHead : base+48 = sentinelPre.length+1+1 := by omega
    simp [t,arithmeticStep,Function.iterate_succ_apply',qAt,qLive,q0,q1,qAddr,endHead,Nat.add_assoc]
  have finish := schedulerAbsoluteCore_run sentinelPre final sentinel n m T ε G S ω q 2
    (by rw [show q = _ from read]; exact selectedRunning)
    (by rw [show _ = t.machine from setHead]; exact qLive)
  dsimp only at finish
  rw [← shape,show _ = t.machine from setHead] at finish
  have charged : q = {v with machine := q.machine,work := v.work+b} := by rw [show q = _ from read]
  have clearState : v = {u with machine := v.machine,work := u.work+3} := rfl
  dsimp only
  rw [show 12*s.machine.nr 2+39 = 2+(b+(3+a)) by dsimp [a,b]; omega,
    Function.iterate_add_apply f 2,Function.iterate_add_apply f b,Function.iterate_add_apply f 3,
    show f^[3] u = v from cleared,show f^[2] q = t from finish]
  refine ⟨?_,rfl,qLive,?_,?_,qNat,qReal,?_⟩
  · change {q with machine := t.machine, work := q.work+2} = _
    have time : q.work+2 = s.work+(2+(b+(3+a))) := by
      have qWork : q.work = v.work+b := congrArg InteractionState.work charged
      have uWork : u.work = s.work+a := congrArg InteractionState.work selectedState
      have vWork : v.work = u.work+3 := rfl
      omega
    rw [time]
    let reset (state : InteractionState) :=
      {state with machine := t.machine, work := s.work+(2+(b+(3+a)))}
    have resetCharged := congrArg reset charged
    have resetClear := congrArg reset clearState
    have resetSelected := congrArg reset selectedState
    change reset q = reset v at resetCharged
    change reset v = reset u at resetClear
    change reset u = reset s at resetSelected
    exact resetCharged.trans (resetClear.trans resetSelected)
  · change q.machine.nr 1 = s.machine.nm dir
    rw [show q = _ from read]
    exact (pointerKeep 1 (Or.inl rfl)).trans selectedSlot
  · change Function.update (Function.update q.machine.nr 8 0) 45 node 45 = node
    rw [Function.update_self]
  · intro j safe
    have allowed : (j = 2 ∨ 8 < j) ∧ j ≠ 0 ∧ j ≠ 8 ∧ j ≠ 26 ∧ j ≠ 27 ∧ j ≠ 45 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨range,nonzero,scratch,contextReg,keyReg,headReg⟩ := allowed
    have qKeep : q.machine.nr j = v.machine.nr j := by
      rw [show q = _ from read]
      exact pointerKeep j (Or.inr range)
    have selected : u.machine.nr j = s.machine.nr j := by
      rcases range with rfl|high
      · exact uBits
      · exact uKeep j high contextReg keyReg
    have clearedReg : v.machine.nr j = u.machine.nr j := by
      change regs j = u.machine.nr j
      simp only [regs,Function.update_of_ne nonzero,Function.update_of_ne scratch]
    change Function.update (Function.update q.machine.nr 8 0) 45 node j = _
    rw [Function.update_of_ne headReg,Function.update_of_ne scratch]
    exact qKeep.trans (clearedReg.trans selected)

private theorem schedulerRetire_piece (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (rows : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (slot : ℕ)
    (layout : P = pre ++ schedulerRetireCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (lookup : s.machine.nm (pieceContextAddress s.machine (s.machine.nr 27)) = slot)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (fits : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56) :
    let ticks := (5+(nodes slot).length*(8*s.machine.nr 2+75))+(12*s.machine.nr 2+39)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧
    SchedulerLedgerContents t.machine (Function.update rows slot (fun _ => none)) (Function.update nodes slot []) ∧
    (∀ key, t.machine.nm (pieceContextAddress s.machine key) =
      (if key = s.machine.nr 27 then 0 else s.machine.nm (pieceContextAddress s.machine key))) ∧
    (∀ key, t.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) =
      s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key)) ∧
    (∀ j, j ∈ ([2,12,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ ctx < 2^s.machine.nr 2, 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
    (∀ i, 3*s.machine.nm 0 < i → i < s.machine.nr 56 →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) := by
  let f := onlineStep P n m 0 T ε G false S ω
  let beforeLoop := pre ++ (schedulerRetireCode pre.length dispatch).take 48
  have len : beforeLoop.length = pre.length+48 := by
    have length : (schedulerRetireCode pre.length dispatch).length = 131 := schedulerRetireHandler.size _ _
    simp [beforeLoop,length]
  have placed : P = beforeLoop ++ schedulerRetireLoopCode beforeLoop.length dispatch ++ post := by
    rw [layout,len]
    simp only [beforeLoop,List.append_assoc]
    rfl
  let prepareTicks := 12*s.machine.nr 2+39
  let u := f^[prepareTicks] s
  let key := s.machine.nr 27
  let addr := pieceContextAddress s.machine key
  obtain ⟨status,atLoop,alive,context,head,nat,real,keep⟩ :=
    schedulerRetire_prepare P pre post dispatch n m T ε G S ω s layout pc live running
  rw [lookup] at context head
  have uBits := keep 2 (by decide)
  have uFloor := keep 56 (by decide)
  have uNext := keep 59 (by decide)
  have uNat : u.machine.nm = Function.update s.machine.nm addr 0 := nat
  have uReal : u.machine.rm = s.machine.rm := real
  have high : s.machine.nr 56 ≤ addr := by
    unfold addr pieceContextAddress pieceDirectoryAddress
    exact retirePiece_ledger_address_outside_io (by omega)
  have outSame : readOutput u.machine = readOutput s.machine := by
    apply readOutput_of_natural_prefix _ real
    intro i hi
    rw [uNat,Function.update_of_ne (by omega : i ≠ addr)]
  have atBank (i : ℕ) (separate : i ≠ 4*key) :
      contextBankView u.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i := by
    unfold contextBankView
    rw [uNat,Function.update_of_ne]
    intro hit
    have logical := (retirePiece_contextAddress_injective (c₁ := 0) (c₂ := 0)
      (by positivity : 0 < 2^s.machine.nr 2) (by positivity : 0 < 2^s.machine.nr 2) hit).2
    change s.machine.nr 56+i = s.machine.nr 56+2*(2*key) at logical
    exact separate (by omega)
  have uBook := book.preserve_coordinator uBits uFloor uNext outSame
    (fun i h => atBank i (by omega))
  have uCount : u.machine.nm 0 = s.machine.nm 0 := by simpa [readOutput] using congrArg List.length outSame
  have uRunning : u.done = false := (congrArg InteractionState.done status).trans running
  have located : u.machine.nr 45 = ledgerRowAddress (u.machine.nr 2) (u.machine.nr 56) slot 0 0 := by
    have atHead : u.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0 := head
    rw [show u.machine.nr 2 = s.machine.nr 2 from uBits,show u.machine.nr 56 = s.machine.nr 56 from uFloor]
    exact atHead
  have drained := schedulerRetire_all P beforeLoop post dispatch n m T ε G S ω placed slot (nodes slot) u rows nodes
    (atLoop.trans len.symm) alive uRunning uBook (by rwa [uNext])
    (by rwa [uBits,uNext]) located rfl
    (by rwa [keep 41 (by decide),uBits]) (by rwa [uCount,uFloor])
  dsimp only at drained
  rw [uBits] at drained
  obtain ⟨retired,returned,stillLive,root,ledger,frame,_,finalRegs⟩ := drained
  dsimp only
  rw [Function.iterate_add_apply f]
  refine ⟨administrative_work status retired,returned,stillLive,root,ledger,?_,?_,?_,?_,?_⟩
  · intro k
    have c := (frame.coordinator (4*k) (by intro j; omega)).1
    rw [uFloor,uBits] at c
    have toDirectory {bank : ℕ → ℕ} : contextBankView bank (s.machine.nr 56) (s.machine.nr 2) 0 (4*k) =
        bank (pieceContextAddress s.machine k) := by
      simp only [contextBankView,pieceContextAddress,pieceDirectoryAddress,show 2*(2*k) = 4*k by omega]
    rw [toDirectory,toDirectory] at c
    rw [c,uNat]
    change Function.update s.machine.nm addr 0 (pieceContextAddress s.machine k) = _
    by_cases same : k = key
    · subst k
      simp [addr,key]
    · have different : pieceContextAddress s.machine k ≠ addr := by
        intro hit
        have := retirePiece_directoryAddress_injective s.machine hit
        exact same (by omega)
      have neqKey : k ≠ s.machine.nr 27 := same
      rw [Function.update_of_ne different,if_neg neqKey]
  · intro k
    have c := (frame.coordinator (8*k+7) (by intro j; omega)).1
    rw [uFloor,uBits] at c
    have equality := c.trans (atBank (8*k+7) (by omega))
    simpa only [frameRemovalAddress,contextBankView,Nat.add_assoc,u] using equality
  · intro j safe
    have included : ([2,12,28,38,40,41,56,57,58,59,60,61,63] : List ℕ).Sublist
        [2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] := by decide
    exact (finalRegs j (included.subset safe)).trans (keep j safe)
  · intro ctx small positive i
    have c := frame.child ctx (by rwa [uBits]) positive i
    rw [uFloor,uBits] at c
    have neq : contextAddress (s.machine.nr 2) ctx (s.machine.nr 56+i) ≠ addr := by
      intro equal
      exact (Nat.ne_of_gt positive) (retirePiece_contextAddress_injective small (by positivity) equal).1
    exact ⟨c.1.trans (by simp only [contextBankView,uNat,Function.update_of_ne neq]),
      c.2.trans (by simp only [contextBankView,uReal])⟩
  · intro i above low
    have c := frame.arrays i (by rwa [uCount]) (by rwa [uFloor])
    exact ⟨c.1.trans (by rw [uNat,Function.update_of_ne (by omega : i ≠ addr)]),c.2.trans (congrFun uReal i)⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_retire_piece_specifications :
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 12*s.machine.nr 2+39
    let dir := pieceContextAddress s.machine (s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+48 ∧ t.machine.halted = false ∧
    t.machine.nr 1 = s.machine.nm dir ∧
    t.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm dir) 0 0 ∧
    t.machine.nm = Function.update s.machine.nm dir 0 ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([2,12,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (rows : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (slot : ℕ)
    (layout : P = pre ++ schedulerRetireCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (lookup : s.machine.nm (pieceContextAddress s.machine (s.machine.nr 27)) = slot)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (fits : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56),
    let ticks := (5+(nodes slot).length*(8*s.machine.nr 2+75))+(12*s.machine.nr 2+39)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧
    SchedulerLedgerContents t.machine (Function.update rows slot (fun _ => none)) (Function.update nodes slot []) ∧
    (∀ key, t.machine.nm (pieceContextAddress s.machine key) =
      (if key = s.machine.nr 27 then 0 else s.machine.nm (pieceContextAddress s.machine key))) ∧
    (∀ key, t.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) =
      s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key)) ∧
    (∀ j, j ∈ ([2,12,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ ctx < 2^s.machine.nr 2, 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
    (∀ i, 3*s.machine.nm 0 < i → i < s.machine.nr 56 →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i)) :=
  ⟨@schedulerRetire_prepare,@schedulerRetire_piece⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1550000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction





private theorem schedulerPrepass_mark : (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 0),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+52
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if s.machine.nm (pieceContextAddress s.machine e.u) = 0 then pre.length else retire) ∧
    t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 60) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    t.machine.nr 56 = s.machine.nr 56 ∧ t.machine.nr 27 = e.u ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  scheduler_prepass_execution_specifications.2.2.2.1











private theorem prepassRetirement_ledger_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1



private theorem schedulerRetire_calibration_instruction : (∀ (base dispatch : ℕ),
    ∀ inst ∈ schedulerRetireCode base dispatch, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op) :=
  scheduler_calibration_specifications.2.2.2.2.2.2.2.2.2.1











private theorem prepassRetire_verified (P scanPre scanPost retirePre retirePost : OnlineProgram)
    (replay childPC bits floor n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (rows : Graph) (tracker : FrameScanState) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (scanLayout : P = scanPre ++ (schedulerFramePrepassCode scanPre.length retirePre.length replay).map .core ++ scanPost)
    (retireLayout : P = retirePre ++ schedulerRetireCode retirePre.length scanPre.length ++ retirePost)
    (rootFits : 1 < 2^bits)
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows tracker (.remove key::rest) s)
    (stride : s.machine.nr 41 = 8*2^bits) (space : 3*s.machine.nm 0 < floor)
    (metadataRoom : ∀ ctx < 2^bits, 3*s.machine.nm 0 < s.machine.nr 57+9*ctx ∧ s.machine.nr 57+9*ctx+9 ≤ floor) :
    let ctx := ready.pieces.slot key
    let cost := 8*bits+52+(if ctx = 0 then 0 else 12*bits+44+(ready.pieces.nodes ctx).length*(8*bits+75))
    ∃ ticks ≤ cost,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan tracker (.remove key)) rest t,
        next.pieces.paused = ready.pieces.paused ∧
        (∀ other, other ≠ key → next.pieces.slot other = ready.pieces.slot other) ∧
        (∀ ctx, ctx ≠ ready.pieces.slot key → next.pieces.nodes ctx = ready.pieces.nodes ctx)) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine := by
  let run := onlineStep P n m 0 T ε G false S ω
  let cursor := ready.cursor
  let piece := ready.pieces
  let i := rows.length-frameRecordCount (.remove key::rest)
  let markTicks := 8*s.machine.nr 2+52
  let u := run^[markTicks] s
  have rank : s.machine.nr 60 = tracker.remaining := cursor.count.trans ready.remaining.symm
  have more : 0 < s.machine.nr 60 := by
    rw [cursor.count]
    exact (Nat.zero_le _).trans_lt (frameRecordCount_positive (.remove key) rest)
  obtain ⟨fuel,decodes⟩ := replayDecodedHead cursor
  obtain ⟨head,found,tag,field⟩ := (decodeEdits_frame_at decodes).2
  have mark := schedulerPrepass_mark scanPre scanPost retirePre.length replay childPC i n m T ε G S ω s
    cursor.pc cursor.live cursor.running more cursor.cursor (by rw [cursor.stride,cursor.width])
    (by rwa [cursor.buffer]) tag
  dsimp only at mark
  rw [← scanLayout,field] at mark
  obtain ⟨uStatus,uPC,uLive,uCount,uCursor,uNat,uReal,uSlot,uWidth,uStride,uFloor,uKey,uKeep⟩ := mark
  let ctx := piece.slot key
  have uWidthAt : u.machine.nr 2 = s.machine.nr 2 := uWidth
  have uBits : u.machine.nr 2 = bits := uWidthAt.trans cursor.width
  have uOffset : u.machine.nr 56 = floor := uFloor.trans cursor.offset
  have uMeta : u.machine.nr 57 = s.machine.nr 57 := uKeep 57 (by decide)
  have uRunning := (congrArg InteractionState.done uStatus).trans cursor.running
  have uRoot : u.machine.nr 1 = 1 := uSlot.trans cursor.slot
  have uOldCount : u.machine.nm 0 = s.machine.nm 0 := by
    have above : floor ≤ frameRemovalAddress bits floor key := by
      unfold frameRemovalAddress
      exact prepassRetirement_ledger_address_outside_io (by omega)
    rw [uNat,cursor.width,cursor.offset,Function.update_of_ne (by omega)]
  have uBuffer : readOutput (activeChildState u.machine childPC) = rows := by
    have markAt := frameRemoval_store_output key (s.machine.nr 60) childPC
      (by simpa only [cursor.width] using uNat) uReal uSlot uWidthAt uFloor
      (by rw [cursor.slot]; decide) (by rwa [cursor.slot,cursor.width])
    exact markAt.trans cursor.buffer
  obtain ⟨uPieces, uSlots, uPaused, _, uNodes, _⟩ :=
    scheduler_root_ledger_frame_specification.2.1 piece key (s.machine.nr 60) uNat uReal uWidthAt uFloor
    (uKeep 59 (by decide)) (uKeep 57 (by decide)) (by rwa [cursor.offset]) (by
      intro b hb
      have bound := (piece.allocated b hb).2.trans_le piece.nextFits
      rw [cursor.width] at bound
      simpa [metadataHead,atContext,cursor.offset] using (metadataRoom _ bound).2)
  have markCal : SchedulerCalibrationFrame s.machine u.machine := by
    have cal := schedulerPrepass_padded_calibration
      (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω) (ticks := 8*s.machine.nr 2+52)
      scanLayout cursor.running (by
        intro padding length
        have localRun := schedulerPrepass_mark padding [] retirePre.length replay childPC i n m T ε G S ω s
          (cursor.pc.trans length.symm) cursor.live cursor.running more cursor.cursor
          (by rw [cursor.stride,cursor.width]) (by rwa [cursor.buffer]) tag
        simpa only [List.append_nil] using And.intro localRun.1 localRun.2.2.1)
    exact cal
  have markFrame := SchedulerAdministrativeFrame.mark key (s.machine.nr 60) uWidthAt uFloor (uKeep 59 (by decide))
    (uKeep 57 (by decide)) (uKeep 41 (by decide)) (uKeep 63 (by decide)) (uKeep 58 (by decide))
    uNat uReal markCal
  have dir : u.machine.nm (pieceContextAddress u.machine key) = ctx := by
    rw [uPieces.directory, uSlots] <;> rfl
  have dist : s.machine.nm (pieceContextAddress s.machine key) = ctx := piece.directory key
  have marks (k : ℕ) : u.machine.nm (frameRemovalAddress bits floor k) = (advanceFrameScan tracker (.remove key)).ranks k := by
    have exact := frameRemoval_store_marks s.machine key (s.machine.nr 60) tracker.ranks (fun j => by
      simpa only [cursor.width,cursor.offset] using ready.table j) k
    rw [uNat,← cursor.offset,← cursor.width,exact,rank]
    rfl
  let finish {t : InteractionState} (closed : t.machine.pc = scanPre.length) (alive : t.machine.halted = false)
      (runStatus : t.done = false) (sameBuffer : readOutput (activeChildState t.machine childPC) = rows)
      (slotAt : t.machine.nr 1 = s.machine.nr 1) (bitsAt : t.machine.nr 2 = s.machine.nr 2)
      (floorAt : t.machine.nr 56 = s.machine.nr 56) (strideAt : t.machine.nr 12 = s.machine.nr 12)
      (remaining : t.machine.nr 60 = u.machine.nr 60) (advanced : t.machine.nr 28 = u.machine.nr 28)
      (table : ∀ k, t.machine.nm (frameRemovalAddress bits floor k) = (advanceFrameScan tracker (.remove key)).ranks k)
      (pieces : SchedulerLiveLedger regs (advancePieceBatches tracker.batches (.remove key)) t.machine) :
      SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan tracker (.remove key)) rest t := by
    refine ⟨frameCursor_advance cursor closed alive runStatus sameBuffer slotAt bitsAt floorAt strideAt
      (remaining.trans uCount) (advanced.trans uCursor),?_,table,pieces⟩
    change tracker.remaining-1 = frameRecordCount rest
    rw [ready.remaining]
    simp [frameRecordCount,pieceEditRecords]
  have exitAt : u.machine.pc = (if ctx = 0 then scanPre.length else retirePre.length) := by
    change u.machine.pc = _ at uPC
    rwa [dist] at uPC
  by_cases absent : ctx = 0
  · have nobody : ∀ b ∈ tracker.batches, b.start.key ≠ key := by
      intro b hb same
      have must := (piece.allocated b hb).1
      rw [same] at must
      change 2 ≤ ctx at must
      omega
    have identical : advancePieceBatches tracker.batches (.remove key) = tracker.batches := by
      apply List.filter_eq_self.mpr
      intro b hb
      simp [nobody b hb]
    let recast : SchedulerLiveLedger regs (advancePieceBatches tracker.batches (.remove key)) u.machine :=
      identical.symm ▸ uPieces
    obtain ⟨pausedSame,slotSame,nodeSame⟩ := liveLedger_cast_fields identical.symm uPieces
    have stoppedAt : u.machine.pc = scanPre.length := exitAt.trans (if_pos absent)
    refine ⟨markTicks,by simp only [markTicks,cursor.width,show ready.pieces.slot key = 0 from absent,if_true,Nat.add_zero,le_refl],?_⟩
    exact ⟨⟨finish stoppedAt uLive uRunning uBuffer uSlot uWidthAt uFloor uStride rfl rfl marks recast,
      pausedSame.trans uPaused,fun other _ => congrFun (slotSame.trans uSlots) other,
      fun slot _ => congrFun (nodeSame.trans uNodes) slot⟩,uStatus,markFrame⟩
  · have present : ∃ b ∈ tracker.batches, b.start.key = key := by
      by_contra none
      exact absent (piece.absent key (fun b hb same => none ⟨b,hb,same⟩))
    obtain ⟨b,hb,bKey⟩ := present
    have uDir : u.machine.nm (pieceContextAddress u.machine (u.machine.nr 27)) = ctx := by rw [uKey,dir]
    have uAllocated : 2 ≤ ctx ∧ ctx < u.machine.nr 59 := by
      rw [uKeep 59 (by decide)]
      simpa only [ctx,← bKey] using piece.allocated b hb
    have uFits : u.machine.nr 59 ≤ 2^u.machine.nr 2 := uPieces.nextFits
    have uSpace : 3*u.machine.nm 0 < u.machine.nr 56 := by rwa [uOldCount,uOffset]
    have retireAt : u.machine.pc = retirePre.length := exitAt.trans (if_neg absent)
    have retired := schedulerRetire_piece P retirePre retirePost scanPre.length n m T ε G S ω u
      uPieces.rows uPieces.nodes ctx retireLayout retireAt uLive uRunning
      uPieces.ledger uDir uAllocated uFits (by rwa [uKeep 41 (by decide),uBits]) uSpace
    dsimp only at retired
    obtain ⟨status,closed,alive,root,ledger,directory,rankTable,kept,bank,arrays⟩ := retired
    let retireTicks := (5+(uPieces.nodes ctx).length*(8*u.machine.nr 2+75))+(12*u.machine.nr 2+39)
    let t := run^[retireTicks] u
    have retireCal : SchedulerCalibrationFrame u.machine t.machine := by
      have cal := schedulerPadded_calibration
        (code := fun start => schedulerRetireCode start scanPre.length)
        (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω)
        (ticks := (5+(uPieces.nodes ctx).length*(8*u.machine.nr 2+75))+(12*u.machine.nr 2+39))
        retireLayout (schedulerRetire_calibration_instruction _ _) uRunning (by
          intro padding length
          have localRun := schedulerRetire_piece (padding ++ schedulerRetireCode padding.length scanPre.length)
            padding [] scanPre.length n m T ε G S ω u uPieces.rows uPieces.nodes ctx (by simp)
            (retireAt.trans length.symm) uLive uRunning uPieces.ledger uDir uAllocated uFits
            (by rwa [uKeep 41 (by decide),uBits]) uSpace
          exact ⟨localRun.1,localRun.2.2.1⟩)
      exact cal
    have keepBits : t.machine.nr 2 = u.machine.nr 2 := kept 2 (by decide)
    have keepFloor : t.machine.nr 56 = u.machine.nr 56 := kept 56 (by decide)
    have newBuffer : readOutput (activeChildState t.machine childPC) = rows := by
      have eqN : contextBankView t.machine.nm (u.machine.nr 56) (u.machine.nr 2) 1 =
          contextBankView u.machine.nm (u.machine.nr 56) (u.machine.nr 2) 1 :=
        funext fun i => (bank 1 (by rwa [uBits]) (by decide) i).1
      have eqR : contextBankView t.machine.rm (u.machine.nr 56) (u.machine.nr 2) 1 =
          contextBankView u.machine.rm (u.machine.nr 56) (u.machine.nr 2) 1 :=
        funext fun i => (bank 1 (by rwa [uBits]) (by decide) i).2
      rw [← uBuffer]
      have rootAt : t.machine.nr 1 = 1 := root
      simp only [readOutput,activeChildState,keepBits,keepFloor,rootAt,uRoot,eqN,eqR]
    have bSlot : uPieces.slot b.start.key = ctx := by
      rw [uSlots, bKey] <;> rfl
    obtain ⟨finishedPieces, finishedSlots, finishedPaused, _, finishedNodes, _⟩ :=
      scheduler_ledger_edit_specifications.2.2.2 (t := t.machine) uPieces b hb
      (by
        intro k
        have address : pieceContextAddress t.machine k = pieceContextAddress u.machine k := by
          simp [pieceContextAddress,pieceDirectoryAddress,keepBits,keepFloor]
        rw [address]
        have dirAt : t.machine.nm (pieceContextAddress u.machine k) =
            (if k = u.machine.nr 27 then 0 else u.machine.nm (pieceContextAddress u.machine k)) := directory k
        rwa [uKey,← bKey,uPieces.directory] at dirAt)
      keepBits keepFloor (kept 59 (by decide)) bank
      (by
        intro b hb other j
        rw [uSlots]
        have bnd : piece.slot b.start.key < 2^u.machine.nr 2 := by
          rw [← uSlots]
          exact (uPieces.allocated b hb).2.trans_le uPieces.nextFits
        rw [uBits] at bnd
        have room := metadataRoom (piece.slot b.start.key) bnd
        have exactHead : metadataHead (atContext u.machine (piece.slot b.start.key)) =
            s.machine.nr 57+9*(piece.slot b.start.key) := by
          simp only [metadataHead,atContext,Function.update_of_ne (by decide : (57 : ℕ) ≠ 1),Function.update_self,uMeta]
        have newHead : metadataHead (atContext t.machine (piece.slot b.start.key)) =
            metadataHead (atContext u.machine (piece.slot b.start.key)) := by
          have keepMeta : t.machine.nr 57 = u.machine.nr 57 := kept 57 (by decide)
          simp only [metadataHead,atContext,Function.update_of_ne (by decide : (57 : ℕ) ≠ 1),Function.update_self,keepMeta]
        change t.machine.nm (metadataHead (atContext t.machine (piece.slot b.start.key))+j.val) = _
        rw [newHead]
        exact (arrays _ (by rw [exactHead,uOldCount]; omega) (by rw [exactHead,uOffset]; have := j.isLt; omega)).1)
      (by rw [bSlot]; exact ledger)
    have batchEq : advancePieceBatches tracker.batches (.remove b.start.key) =
        advancePieceBatches tracker.batches (.remove key) := by rw [bKey]
    let transported : SchedulerLiveLedger regs (advancePieceBatches tracker.batches (.remove key)) t.machine :=
      batchEq ▸ finishedPieces
    obtain ⟨pausedSame,slotSame,nodeSame⟩ := liveLedger_cast_fields batchEq finishedPieces
    have rankAt (k : ℕ) : t.machine.nm (frameRemovalAddress bits floor k) =
        (advanceFrameScan tracker (.remove key)).ranks k := by
      have output : t.machine.nm (frameRemovalAddress (u.machine.nr 2) (u.machine.nr 56) k) =
          u.machine.nm (frameRemovalAddress (u.machine.nr 2) (u.machine.nr 56) k) := rankTable k
      rw [uBits,uOffset] at output
      exact output.trans (marks k)
    let assembled := finish closed alive ((congrArg InteractionState.done status).trans uRunning) newBuffer
      (root.trans cursor.slot.symm) (keepBits.trans uWidthAt) (keepFloor.trans uFloor) ((kept 12 (by decide)).trans uStride)
      (kept 60 (by decide)) (kept 28 (by decide)) rankAt transported
    have retireCost : retireTicks = (5+(piece.nodes ctx).length*(8*bits+75))+(12*bits+39) := by
      change (5+(uPieces.nodes ctx).length*(8*u.machine.nr 2+75))+(12*u.machine.nr 2+39) = _
      rw [uNodes, uBits]
    have total : retireTicks+markTicks ≤ 8*bits+52+
        (if ctx = 0 then 0 else 12*bits+44+(piece.nodes ctx).length*(8*bits+75)) := by
      rw [retireCost,if_neg absent]
      have markCost : markTicks = 8*bits+52 := congrArg (fun w => 8*w+52) cursor.width
      rw [markCost]
      omega
    refine ⟨retireTicks+markTicks,total,?_⟩
    rw [Function.iterate_add_apply run retireTicks markTicks]
    refine ⟨⟨assembled,?_,?_,?_⟩,administrative_work uStatus status,
      markFrame.trans ⟨keepBits,keepFloor,kept 59 (by decide),kept 57 (by decide),kept 41 (by decide),
        kept 63 (by decide),kept 58 (by decide),bank,arrays,retireCal⟩ (by rw [uOldCount])⟩
    · change transported.paused = piece.paused
      exact pausedSame.trans (finishedPaused.trans uPaused)
    · intro other different
      change transported.slot other = piece.slot other
      have notRetired : other ≠ b.start.key := by rwa [bKey]
      have retiredAt := congrFun finishedSlots other
      rw [Function.update_of_ne notRetired, uSlots] at retiredAt
      exact (congrFun slotSame other).trans retiredAt
    · intro ctx different
      change transported.nodes ctx = piece.nodes ctx
      have outside : ctx ≠ uPieces.slot b.start.key := by rwa [bSlot]
      have retiredAt := congrFun finishedNodes ctx
      rw [Function.update_of_ne outside, uNodes] at retiredAt
      exact (congrFun nodeSame ctx).trans retiredAt

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_prepass_retirement (P scanPre scanPost retirePre retirePost : OnlineProgram)
    (replay childPC bits floor n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (rows : Graph) (tracker : FrameScanState) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (scanLayout : P = scanPre ++ (schedulerFramePrepassCode scanPre.length retirePre.length replay).map .core ++ scanPost)
    (retireLayout : P = retirePre ++ schedulerRetireCode retirePre.length scanPre.length ++ retirePost)
    (rootFits : 1 < 2^bits)
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows tracker (.remove key::rest) s)
    (stride : s.machine.nr 41 = 8*2^bits) (space : 3*s.machine.nm 0 < floor)
    (metadataRoom : ∀ ctx < 2^bits, 3*s.machine.nm 0 < s.machine.nr 57+9*ctx ∧ s.machine.nr 57+9*ctx+9 ≤ floor) :
    let ctx := ready.pieces.slot key
    let cost := 8*bits+52+(if ctx = 0 then 0 else 12*bits+44+(ready.pieces.nodes ctx).length*(8*bits+75))
    ∃ ticks ≤ cost,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan tracker (.remove key)) rest t,
        next.pieces.paused = ready.pieces.paused ∧
        (∀ other, other ≠ key → next.pieces.slot other = ready.pieces.slot other) ∧
        (∀ ctx, ctx ≠ ready.pieces.slot key → next.pieces.nodes ctx = ready.pieces.nodes ctx)) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine :=
  prepassRetire_verified P scanPre scanPost retirePre retirePost replay childPC bits floor n m T
    regs ε G S ω rows tracker key rest s scanLayout retireLayout rootFits ready stride space metadataRoom
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u1

private theorem schedulerRouted_of_no_draw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1











private theorem scheduler_normalized_frame : (∀ {State : Type bundle_u1} (step : State → State) (machine : State → InteractionState)
    (regs : List (Bool × ℕ)) (prepass replay childPC bits root floor : ℕ) (rows : Graph)
    (edits : List PieceEdit)
    (batches : List PieceBatch) (start : State)
    (scanExtra : ∀ scan suffix s, SchedulerPassInvariant regs prepass childPC bits root floor rows scan suffix (machine s) → Prop)
    (replayExtra : ∀ scan suffix s, SchedulerPassInvariant regs replay childPC bits root floor rows scan suffix (machine s) → Prop)
    (initial : ∃ ready, scanExtra ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits start ready)
    (scanOne : ∀ scan edit rest s ready,
      scanExtra scan (edit::rest) s ready →
      ∃ ticks, ∃ next,
        scanExtra (advanceFrameScan scan edit) rest (step^[ticks] s) next)
    (restart : ∀ ranks survivors s ready,
      scanExtra ⟨0,ranks,survivors⟩ [] s ready →
      ∃ ticks, ∃ next,
        replayExtra ⟨frameRecordCount edits,ranks,survivors⟩ edits (step^[ticks] s) next)
    (replayOne : ∀ scan edit rest s ready,
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      replayExtra scan (edit::rest) s ready →
      ∃ ticks, ∃ next, replayExtra (advanceFrameReplay scan edit) rest (step^[ticks] s) next),
    ∃ ticks, ∃ ready,
      replayExtra ⟨0,(fun _ => 0),edits.foldl advancePieceBatches batches⟩ [] (step^[ticks] start) ready) :=
  scheduler_pass_invariant_specifications.{bundle_u1}.2.2

private theorem bernsteinOnlineStep_fetch {P Q : OnlineProgram} {n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : (ℕ → ℝ)} {s : InteractionState}
    (fetch : P[s.machine.pc]? = Q[s.machine.pc]?) :
    onlineStep P n m 0 T ε G false S ω s = onlineStep Q n m 0 T ε G false S ω s := by
  classical
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, stopped]
  cases hQ : Q[s.machine.pc]? with
  | none =>
    have hP : P[s.machine.pc]? = none := fetch.trans hQ
    simp [onlineStep, stopped, hP, hQ]
  | some op =>
    have hP : P[s.machine.pc]? = some op := fetch.trans hQ
    cases op <;> simp [onlineStep, stopped, hP, hQ, arithmeticStep, List.getElem?_map]

private theorem bernsteinStopped_at_later
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {i ticks : ℕ} (before : i ≤ ticks)
    (stopped : let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      q.done = true ∨ q.machine.halted = true) :
    (onlineStep P n m 0 T ε G false S ω)^[ticks] s =
      (onlineStep P n m 0 T ε G false S ω)^[i] s := by
  let step := onlineStep P n m 0 T ε G false S ω
  let q := step^[i] s
  have idle : q.done = true ∨ q.machine.halted = true := stopped
  have fixed : step q = q := by simp [step, onlineStep, idle]
  change step^[ticks] s = q
  rw [show ticks = (ticks-i)+i by omega, Function.iterate_add_apply]
  exact Function.iterate_fixed fixed _

private def bernsteinGuardAddresses (start : ℕ) (addresses : List ℕ) (code : OnlineProgram) : OnlineProgram :=
  code.mapIdx fun i instruction => if start+i ∈ addresses then .core .halt else instruction

private theorem bernsteinGuardAddresses_length (start : ℕ) (addresses : List ℕ) (code : OnlineProgram) :
    (bernsteinGuardAddresses start addresses code).length = code.length := by
  simp [bernsteinGuardAddresses]

private theorem bernsteinGuardAddresses_append (start : ℕ) (addresses : List ℕ) (left right : OnlineProgram) :
    bernsteinGuardAddresses start addresses (left++right) =
      bernsteinGuardAddresses start addresses left ++ bernsteinGuardAddresses (start+left.length) addresses right := by
  have shift (i : ℕ) : start+(i+left.length) = start+left.length+i := by omega
  simp only [bernsteinGuardAddresses,List.mapIdx_append,shift]

private theorem bernsteinGuardAddresses_keep (start : ℕ) (addresses : List ℕ) (code : OnlineProgram)
    (outside : ∀ pc ∈ addresses, pc < start ∨ start+code.length ≤ pc) :
    bernsteinGuardAddresses start addresses code = code := by
  apply List.ext_getElem?
  intro i
  by_cases within : i < code.length
  · have safe : start+i ∉ addresses := by
      intro member
      rcases outside _ member with below | above <;> omega
    simp [bernsteinGuardAddresses,within,safe]
  · rw [List.getElem?_eq_none (by rw [bernsteinGuardAddresses_length]; omega),
      List.getElem?_eq_none (by omega)]

private theorem bernsteinGuardAddresses_fetch
    (P : OnlineProgram) (addresses : List ℕ) (pc : ℕ) :
    (bernsteinGuardAddresses 0 addresses P)[pc]? =
      P[pc]?.map (fun instruction => if pc ∈ addresses then .core .halt else instruction) := by
  simp [bernsteinGuardAddresses]

/-- A live endpoint certifies that none of the protected addresses were
executed. All preceding states agree with the installed program. -/
private theorem bernsteinGuardAddresses_transfer
    (P : OnlineProgram) (addresses : List ℕ) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ) :
    let guarded := onlineStep (bernsteinGuardAddresses 0 addresses P) n m 0 T ε G false S ω
    let installed := onlineStep P n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      (∀ i < ticks, (installed^[i] s).machine.pc ∉ addresses) := by
  dsimp only
  let code := bernsteinGuardAddresses 0 addresses P
  let guarded := onlineStep code n m 0 T ε G false S ω
  let installed := onlineStep P n m 0 T ε G false S ω
  intro running live
  have active (i : ℕ) (within : i ≤ ticks) :
      (guarded^[i] s).done = false ∧ (guarded^[i] s).machine.halted = false := by
    by_contra! stopped
    have halted : (guarded^[i] s).done = true ∨ (guarded^[i] s).machine.halted = true := by
      cases hd : (guarded^[i] s).done <;>
        cases hh : (guarded^[i] s).machine.halted <;> simp_all
    have steady := bernsteinStopped_at_later code n m T ε G S ω s within halted
    change guarded^[ticks] s = guarded^[i] s at steady
    rw [steady] at running live
    simp [running,live] at halted
  have safe (i : ℕ) (before : i < ticks) : (guarded^[i] s).machine.pc ∉ addresses := by
    intro blocked
    let q := guarded^[i] s
    have fetched := bernsteinGuardAddresses_fetch P addresses q.machine.pc
    change code[q.machine.pc]? = _ at fetched
    have stop : (guarded q).machine.halted = true := by
      obtain ⟨qRunning,qLive⟩ := active i before.le
      change q.done = false at qRunning
      change q.machine.halted = false at qLive
      change q.machine.pc ∈ addresses at blocked
      cases pc : P[q.machine.pc]? <;>
        simp [guarded,onlineStep,qRunning,qLive,fetched,blocked,pc,arithmeticStep,List.getElem?_map]
    have alive := (active (i+1) (by omega)).2
    rw [Function.iterate_succ_apply'] at alive
    exact Bool.false_ne_true (alive.symm.trans stop)
  have agrees (i : ℕ) (within : i ≤ ticks) : installed^[i] s = guarded^[i] s := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      apply bernsteinOnlineStep_fetch
      symm
      have outside := safe i (by omega)
      simpa [code,outside] using bernsteinGuardAddresses_fetch P addresses (guarded^[i] s).machine.pc
  exact ⟨agrees,fun i before => by rw [agrees i before.le]; exact safe i before⟩

private theorem executeCheckedNormalizedFrame (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (publish erase birth childPC bits floor slots n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (edits : List PieceEdit)
    (batches : List PieceBatch) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (scanLayout : P = scanPre ++
      (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core ++ scanPost)
    (retireLayout : P = retirePre ++ schedulerRetireCode retirePre.length scanPre.length ++ retirePost)
    (replayLayout : P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erase birth).map .core ++ replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length publish erase birth).length)
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (initial : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (scanExtra : ∀ scan suffix q, (Fin (slots+1) → BucketTape) →
      SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan suffix q → Prop)
    (replayExtra : ∀ scan suffix q, (Fin (slots+1) → BucketTape) →
      SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan suffix q → Prop)
    (extraInitial : scanExtra ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s tapes initial)
    (replaySpace : ∀ scan edit rest q unread
      (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      replayExtra scan (edit::rest) q unread ready → 3*q.machine.nm 0 < floor)
    (metadataSpace : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      replayExtra scan (edit::rest) q unread state →
      ∀ b ∈ scan.batches, metadataHead (atContext q.machine (state.pieces.slot b.start.key))+9 ≤ floor)
    (scanSpace : ∀ scan key rest q unread
      (state : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan (.remove key::rest) q),
      scanExtra scan (.remove key::rest) q unread state →
      let ctx := state.pieces.slot key
      q.machine.nr 41 = 8*2^bits ∧ 3*q.machine.nm 0 < floor ∧
      (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor))
    (extraScan : ∀ scan edit rest q unread ticks ready,
      scanExtra scan (edit::rest) q unread ready →
      ticks ≤ (match edit with
        | .remove key =>
          let ctx := ready.pieces.slot key
          8*bits+52+(if ctx = 0 then 0 else 12*bits+44+(ready.pieces.nodes ctx).length*(8*bits+75))
        | _ => 4*bits+41) →
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan scan edit) rest t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+ticks → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      (∀ key, (match edit with | .remove other => key ≠ other | _ => True) →
        next.pieces.slot key = ready.pieces.slot key) →
      ready.pieces.retirementRows (edit::rest) = next.pieces.retirementRows rest +
        (match edit with
          | .remove key => if ready.pieces.slot key = 0 then 0 else (ready.pieces.nodes (ready.pieces.slot key)).length
          | _ => 0) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      scanExtra (advanceFrameScan scan edit) rest t unread next)
    (extraRestart : ∀ ranks survivors q unread ready,
      scanExtra ⟨0,ranks,survivors⟩ [] q unread ready →
      let t := (onlineStep P n m 0 T ε G false S ω)^[8*bits+25] q
      ∀ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows ⟨frameRecordCount edits,ranks,survivors⟩ edits t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+(8*bits+25) → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      next.pieces.slot = ready.pieces.slot →
      (∀ i < 8*bits+25, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      replayExtra ⟨frameRecordCount edits,ranks,survivors⟩ edits t unread next)
    (extraSkip : ∀ scan edit rest q unread ticks ready,
      replayExtra scan (edit::rest) q unread ready →
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      (match edit with | .remove _ => True | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest) →
      ticks ≤ 8*bits+62 →
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows (advanceFrameReplay scan edit) rest t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+ticks → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      next.pieces.slot = ready.pieces.slot →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      replayExtra (advanceFrameReplay scan edit) rest t unread next)
    (activate : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun q => popActivationTape (schedulerActiveSlot slots q))
      ∀ scan edit rest q unread ready,
      replayExtra scan (edit::rest) q unread ready →
      edit ∈ edits →
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∃ ticks, let t := routed^[ticks] (q,unread)
        ∃ next, replayExtra (advanceFrameReplay scan edit) rest t.1 t.2 next ∧ t.1.outputs = q.outputs ∧ t.1.G = q.G) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks, let t := routed^[ticks] (s,tapes)
      ∃ next, replayExtra ⟨0,(fun _ => 0),edits.foldl advancePieceBatches batches⟩ [] t.1 t.2 next ∧
      t.1.outputs = s.outputs ∧ t.1.G = s.G := by
  let run := onlineStep P n m 0 T ε G false S ω
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun q => popActivationTape (schedulerActiveSlot slots q))
  let State := InteractionState × (Fin (slots+1) → BucketTape)
  let blocked := List.range coordinator ++ «protected»
  let guard start code := bernsteinGuardAddresses start blocked code
  let guarded := guard 0 P
  let scanGuard := guard 0 scanPre
  let retireGuard := guard 0 retirePre
  let replayGuard := guard 0 replayPre
  let scanCode := (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map OnlineInstruction.core
  let retireCode := schedulerRetireCode retirePre.length scanPre.length
  let replayCode := (schedulerFrameReplayCode replayPre.length publish erase birth).map OnlineInstruction.core
  let scanGuardPost := guard (scanPre.length+scanCode.length) scanPost
  let retireGuardPost := guard (retirePre.length+retireCode.length) retirePost
  let replayGuardPost := guard (replayPre.length+replayCode.length) replayPost
  have scanLength : scanGuard.length = scanPre.length := bernsteinGuardAddresses_length _ _ _
  have retireLength : retireGuard.length = retirePre.length := bernsteinGuardAddresses_length _ _ _
  have replayLength : replayGuard.length = replayPre.length := bernsteinGuardAddresses_length _ _ _
  have keepBlock (pre code post : OnlineProgram) (above : coordinator ≤ pre.length)
      (outside : ∀ pc ∈ «protected», pc < pre.length ∨ pre.length+code.length ≤ pc) :
      guard 0 (pre++code++post) = guard 0 pre++code++guard (pre.length+code.length) post := by
    have safe (pc : ℕ) (member : pc ∈ blocked) : pc < pre.length ∨ pre.length+code.length ≤ pc := by
      rcases List.mem_append.mp member with native | monitored
      · exact Or.inl ((List.mem_range.mp native).trans_le above)
      · exact outside pc monitored
    simp only [guard,List.append_assoc,bernsteinGuardAddresses_append,Nat.zero_add,
      bernsteinGuardAddresses_keep pre.length blocked code safe]
  have guardedScan : guarded = scanGuard ++
      (schedulerFramePrepassCode scanGuard.length retireGuard.length replayGuard.length).map .core ++ scanGuardPost := by
    rw [scanLength,retireLength,replayLength]
    exact (congrArg (guard 0) scanLayout).trans
      (keepBlock scanPre scanCode scanPost scanAbove (by simpa only [scanCode,List.length_map] using protection.scan))
  have guardedRetire : guarded = retireGuard ++ schedulerRetireCode retireGuard.length scanGuard.length ++ retireGuardPost := by
    rw [scanLength,retireLength]
    exact (congrArg (guard 0) retireLayout).trans
      (keepBlock retirePre retireCode retirePost retireAbove protection.retire)
  have guardedReplay : guarded = replayGuard ++
      (schedulerFrameReplayCode replayGuard.length publish erase birth).map .core ++ replayGuardPost := by
    rw [replayLength]
    exact (congrArg (guard 0) replayLayout).trans
      (keepBlock replayPre replayCode replayPost replayAbove (by simpa only [replayCode,List.length_map] using protection.replay))
  let transfer := bernsteinGuardAddresses_transfer P blocked n m T ε G S ω
  have windowOf {q : InteractionState} {ticks : ℕ}
      (safe : ∀ i < ticks, (run^[i] q).machine.pc ∉ blocked) :
      ∀ i < ticks, coordinator ≤ (run^[i] q).machine.pc ∧ (run^[i] q).machine.pc ∉ «protected» := by
    intro i within
    have absent := safe i within
    refine ⟨Nat.le_of_not_gt (fun early => absent (List.mem_append_left _ (List.mem_range.mpr early))),
      fun seen => absent (List.mem_append_right _ seen)⟩
  let Scan (scan : FrameScanState) (rest : List PieceEdit) (q : State) (ready : _) :=
    scanExtra scan rest q.1 q.2 ready ∧ q.1.outputs = s.outputs ∧ q.1.G = s.G
  let Replay (scan : FrameScanState) (rest : List PieceEdit) (q : State) (ready : _) :=
    replayExtra scan rest q.1 q.2 ready ∧ q.1.outputs = s.outputs ∧ q.1.G = s.G ∧ rest.Sublist edits
  have lift (q : State) (ticks : ℕ) (same : (run^[ticks] q.1).history.2.2 = q.1.history.2.2) :
      routed^[ticks] q = (run^[ticks] q.1,q.2) := by
    rcases q with ⟨q,unread⟩
    exact schedulerRouted_of_no_draw slots P n m T ε G S q unread ω ticks same
  have scanStep (scan : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (q : State)
      (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan (edit::rest) q.1)
      (extra : Scan scan (edit::rest) q ready) :
      ∃ ticks, ∃ next, Scan (advanceFrameScan scan edit) rest (routed^[ticks] q) next := by
    by_cases removal : ∃ key, edit = .remove key
    · obtain ⟨key,rfl⟩ := removal
      obtain ⟨stride,room,metadataBound⟩ := scanSpace scan key rest q.1 q.2 ready extra.1
      have checked := scheduler_prepass_retirement guarded scanGuard scanGuardPost retireGuard retireGuardPost replayGuard.length
        childPC bits floor n m T regs ε G S ω rows scan key rest q.1 guardedScan guardedRetire rootFits
        (ready.relabel_entry scanLength.symm) stride room metadataBound
      simp only [scanLength] at checked
      obtain ⟨ticks,cost,finished⟩ := checked
      have passage := transfer q.1 ticks
        (by obtain ⟨next,_⟩ := finished.1; exact next.cursor.running)
        (by obtain ⟨next,_⟩ := finished.1; exact next.cursor.live)
      rw [← passage.1 ticks le_rfl] at finished
      obtain ⟨⟨next,paused,survivors,nodes⟩,status,frame⟩ := finished
      have sameTrace := congrArg (fun z : InteractionState => z.history.2.2) status
      have charged := congrArg InteractionState.work status
      refine ⟨ticks,?_⟩
      rw [lift q ticks sameTrace]
      let rejoined := next.relabel_entry scanLength
      have debit := ready.pieces.retirementRows_remove (rest := rest) rejoined.pieces survivors nodes
      have carry := extraScan scan (.remove key) rest q.1 q.2 ticks ready extra.1 cost rejoined
        sameTrace charged frame paused survivors
        (debit.trans (Nat.add_comm _ _)) (windowOf passage.2)
      exact ⟨rejoined,carry,
        (congrArg InteractionState.outputs status).trans extra.2.1,(congrArg InteractionState.G status).trans extra.2.2⟩
    · have other : ∀ key, edit ≠ .remove key := fun key h => removal ⟨key,h⟩
      have advanced := schedulerPrepass_other scanGuard scanGuardPost retireGuard.length replayGuard.length childPC bits 1 floor
        n m T regs ε G S ω rows scan edit rest q.1 other (ready.relabel_entry scanLength.symm)
      dsimp only at advanced
      rw [← guardedScan] at advanced
      obtain ⟨ticks,cost,finished⟩ := advanced
      have passage := transfer q.1 ticks
        (by obtain ⟨next,_⟩ := finished.1; exact next.cursor.running)
        (by obtain ⟨next,_⟩ := finished.1; exact next.cursor.live)
      rw [← passage.1 ticks le_rfl] at finished
      obtain ⟨⟨next,paused,slotsKept,nodes⟩,status,frame⟩ := finished
      have sameTrace := congrArg (fun z : InteractionState => z.history.2.2) status
      have charged := congrArg InteractionState.work status
      refine ⟨ticks,?_⟩
      rw [lift q ticks sameTrace]
      have same : (advanceFrameScan scan edit).batches = scan.batches := by
        cases edit with
        | remove k => exact (other k rfl).elim
        | eraseEdge _ _ | create _ _ _ => rfl
      let rejoined : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
          (advanceFrameScan scan edit) rest _ :=
        next.relabel_entry (by first | exact scanLength | rfl)
      have debit := ready.pieces.retirementRows_other (rest := rest) rejoined.pieces same slotsKept nodes other
      have carry := extraScan scan edit rest q.1 q.2 ticks ready extra.1 (by
        cases edit with
        | remove key => exact (other key rfl).elim
        | eraseEdge key id => exact cost
        | create key labels edges => exact cost) rejoined
        sameTrace charged frame paused
        (fun key _ => congrFun slotsKept key) (by
          cases edit with
          | remove k => exact (other k rfl).elim
          | eraseEdge _ _ | create _ _ _ => simpa using debit) (windowOf passage.2)
      exact ⟨rejoined,carry,
        (congrArg InteractionState.outputs status).trans extra.2.1,(congrArg InteractionState.G status).trans extra.2.2⟩
  have restart (ranks : ℕ → ℕ) (survivors : List PieceBatch) (q : State)
      (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows ⟨0,ranks,survivors⟩ [] q.1)
      (extra : Scan ⟨0,ranks,survivors⟩ [] q ready) :
      ∃ ticks, ∃ next, Replay ⟨frameRecordCount edits,ranks,survivors⟩ edits (routed^[ticks] q) next := by
    have advanced := schedulerPrepass_restart scanGuard scanGuardPost retireGuard.length replayGuard.length childPC bits 1 floor n m T
      regs ε G S ω rows edits ranks survivors q.1 decoded (ready.relabel_entry scanLength.symm)
    dsimp only at advanced
    rw [← guardedScan,replayLength] at advanced
    have passage := transfer q.1 (8*bits+25)
      (by obtain ⟨next,_⟩ := advanced.1; exact next.cursor.running)
      (by obtain ⟨next,_⟩ := advanced.1; exact next.cursor.live)
    rw [← passage.1 (8*bits+25) le_rfl] at advanced
    obtain ⟨⟨next,paused,slotsKept⟩,status,frame⟩ := advanced
    refine ⟨8*bits+25,?_⟩
    have sameTrace := congrArg (fun z : InteractionState => z.history.2.2) status
    have charged := congrArg InteractionState.work status
    rw [lift q _ sameTrace]
    have carry := extraRestart ranks survivors q.1 q.2 ready extra.1 next
      sameTrace charged frame paused slotsKept (windowOf passage.2)
    exact ⟨next,carry,
      (congrArg InteractionState.outputs status).trans extra.2.1,
      (congrArg InteractionState.G status).trans extra.2.2,List.Sublist.refl _⟩
  have replayStep (scan : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (q : State)
      (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q.1)
      (ranks : scan.ranks = fun key => lastRemovalRank key (edit::rest))
      (extra : Replay scan (edit::rest) q ready) :
      ∃ ticks, ∃ next, Replay (advanceFrameReplay scan edit) rest (routed^[ticks] q) next := by
    have remaining : rest.Sublist edits := (List.sublist_cons_self _ _).trans extra.2.2.2
    by_cases skip : match edit with | .remove _ => True | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest
    · have advanced := schedulerReplay_skip replayGuard replayGuardPost publish erase birth childPC bits 1 floor n m T
        regs ε G S ω rows scan edit rest q.1 (ready.relabel_entry replayLength.symm)
        ranks (by cases edit <;> exact skip) (by decide) rootFits
        (replaySpace scan edit rest q.1 q.2 ready extra.1) (metadataSpace scan edit rest q.1 q.2 ready extra.1)
      dsimp only at advanced
      rw [← guardedReplay] at advanced
      obtain ⟨ticks,cost,finished⟩ := advanced
      have passage := transfer q.1 ticks
        (by obtain ⟨next,_⟩ := finished.1; exact next.cursor.running)
        (by obtain ⟨next,_⟩ := finished.1; exact next.cursor.live)
      rw [← passage.1 ticks le_rfl] at finished
      obtain ⟨⟨next,paused,slotsKept⟩,_,status,frame⟩ := finished
      have sameTrace := congrArg (fun z : InteractionState => z.history.2.2) status
      have charged := congrArg InteractionState.work status
      refine ⟨ticks,?_⟩
      rw [lift q ticks sameTrace]
      let rejoined := next.relabel_entry replayLength
      have carry := extraSkip scan edit rest q.1 q.2 ticks ready extra.1 ranks (by cases edit <;> exact skip) cost rejoined
        sameTrace charged frame paused slotsKept (windowOf passage.2)
      exact ⟨rejoined,carry,
        (congrArg InteractionState.outputs status).trans extra.2.1,
        (congrArg InteractionState.G status).trans extra.2.2.1,remaining⟩
    · rcases q with ⟨q,unread⟩
      have member : edit ∈ edits := extra.2.2.2.subset (by simp)
      obtain ⟨ticks,advanced,after,outputs,graph⟩ :=
        activate scan edit rest q unread ready extra.1 member ranks (by cases edit <;> simpa using skip)
      exact ⟨ticks,advanced,after,outputs.trans extra.2.1,graph.trans extra.2.2.1,remaining⟩
  obtain ⟨ticks,result,extra⟩ := scheduler_normalized_frame routed Prod.fst regs scanPre.length replayPre.length childPC bits 1 floor
    rows edits batches (s,tapes) Scan Replay ⟨initial,extraInitial,rfl,rfl⟩
    scanStep restart replayStep
  exact ⟨ticks,result,extra.1,extra.2.1,extra.2.2.1⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_execute_normalized_frame (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (publish erase birth childPC bits floor slots n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (edits : List PieceEdit)
    (batches : List PieceBatch) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (scanLayout : P = scanPre ++
      (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core ++ scanPost)
    (retireLayout : P = retirePre ++ schedulerRetireCode retirePre.length scanPre.length ++ retirePost)
    (replayLayout : P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erase birth).map .core ++ replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length publish erase birth).length)
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (initial : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (scanExtra : ∀ scan suffix q, (Fin (slots+1) → BucketTape) →
      SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan suffix q → Prop)
    (replayExtra : ∀ scan suffix q, (Fin (slots+1) → BucketTape) →
      SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan suffix q → Prop)
    (extraInitial : scanExtra ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s tapes initial)
    (replaySpace : ∀ scan edit rest q unread
      (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      replayExtra scan (edit::rest) q unread ready → 3*q.machine.nm 0 < floor)
    (metadataSpace : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      replayExtra scan (edit::rest) q unread state →
      ∀ b ∈ scan.batches, metadataHead (atContext q.machine (state.pieces.slot b.start.key))+9 ≤ floor)
    (scanSpace : ∀ scan key rest q unread
      (state : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan (.remove key::rest) q),
      scanExtra scan (.remove key::rest) q unread state →
      let ctx := state.pieces.slot key
      q.machine.nr 41 = 8*2^bits ∧ 3*q.machine.nm 0 < floor ∧
      (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor))
    (extraScan : ∀ scan edit rest q unread ticks ready,
      scanExtra scan (edit::rest) q unread ready →
      ticks ≤ (match edit with
        | .remove key =>
          let ctx := ready.pieces.slot key
          8*bits+52+(if ctx = 0 then 0 else 12*bits+44+(ready.pieces.nodes ctx).length*(8*bits+75))
        | _ => 4*bits+41) →
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan scan edit) rest t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+ticks → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      (∀ key, (match edit with | .remove other => key ≠ other | _ => True) →
        next.pieces.slot key = ready.pieces.slot key) →
      ready.pieces.retirementRows (edit::rest) = next.pieces.retirementRows rest +
        (match edit with
          | .remove key => if ready.pieces.slot key = 0 then 0 else (ready.pieces.nodes (ready.pieces.slot key)).length
          | _ => 0) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      scanExtra (advanceFrameScan scan edit) rest t unread next)
    (extraRestart : ∀ ranks survivors q unread ready,
      scanExtra ⟨0,ranks,survivors⟩ [] q unread ready →
      let t := (onlineStep P n m 0 T ε G false S ω)^[8*bits+25] q
      ∀ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows ⟨frameRecordCount edits,ranks,survivors⟩ edits t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+(8*bits+25) → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      next.pieces.slot = ready.pieces.slot →
      (∀ i < 8*bits+25, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      replayExtra ⟨frameRecordCount edits,ranks,survivors⟩ edits t unread next)
    (extraSkip : ∀ scan edit rest q unread ticks ready,
      replayExtra scan (edit::rest) q unread ready →
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      (match edit with | .remove _ => True | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest) →
      ticks ≤ 8*bits+62 →
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows (advanceFrameReplay scan edit) rest t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+ticks → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      next.pieces.slot = ready.pieces.slot →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      replayExtra (advanceFrameReplay scan edit) rest t unread next)
    (activate : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun q => popActivationTape (schedulerActiveSlot slots q))
      ∀ scan edit rest q unread ready,
      replayExtra scan (edit::rest) q unread ready →
      edit ∈ edits →
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∃ ticks, let t := routed^[ticks] (q,unread)
        ∃ next, replayExtra (advanceFrameReplay scan edit) rest t.1 t.2 next ∧ t.1.outputs = q.outputs ∧ t.1.G = q.G) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks, let t := routed^[ticks] (s,tapes)
      ∃ next, replayExtra ⟨0,(fun _ => 0),edits.foldl advancePieceBatches batches⟩ [] t.1 t.2 next ∧
      t.1.outputs = s.outputs ∧ t.1.G = s.G :=
  executeCheckedNormalizedFrame P scanPre scanPost replayPre replayPost retirePre retirePost
    publish erase birth childPC bits floor slots n m T regs ε G S ω rows edits batches s tapes
    scanLayout retireLayout replayLayout coordinator scanAbove retireAbove replayAbove «protected»
    protection rootFits decoded initial scanExtra replayExtra extraInitial replaySpace metadataSpace
    scanSpace extraScan extraRestart extraSkip activate
end

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open VehicleRoutingSurvey.Routing
open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private retireHeadTest from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private contractedRow from Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open private ledgerInsertRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch

theorem solution :
  ((∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes nextNodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index position : ℕ) (fits : slot < 2^s.nr 2)
    (indexed : s.nm (ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0) = position+1)
    (inside : position < s.nm 0)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (count : t.nm 0 = s.nm 0-1)
    (lookup : ∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = position then s.nm 0-1 else i]?)
    (positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (owners : ∀ i < t.nm 0, t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)) =
      s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) ((if i = position then s.nm 0-1 else i)+1)))
    (cycles : ∀ ctx, 2 ≤ ctx → ctx < s.nr 59 →
      let head := ledgerRowAddress (s.nr 2) (s.nr 56) ctx 0 0
      (head::nextNodes ctx).Nodup ∧ LedgerCycle t.nm (8*2^s.nr 2) head (nextNodes ctx) ∧
      (∀ i, ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0 ∈ nextNodes ctx ↔
        (ledgerEraseRow row slot index ctx i).isSome = true) ∧
      (∀ addr ∈ nextNodes ctx, ∃ i, addr = ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0)),
    SchedulerLedgerContents t (ledgerEraseRow row slot index) nextNodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index position : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (roomSlots : s.nr 59 ≤ 2^s.nr 2)
    (present : (row slot index).isSome = true)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (ready : SchedulerEraseRow s position)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (count : t.nm 0 = s.nm 0-1)
    (lookup : ∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = position then s.nm 0-1 else i]?)
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (changes : let p := s.nr 44
      let d := s.nr 41
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let last := s.nm (owner (s.nm 0))
      let next := s.nm (p+d)
      let prev := s.nm (p+d+d)
      let positions := Function.update (Function.update (Function.update s.nm (owner (position+1)) last)
        last (position+1)) p 0
      let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
      ∀ i, s.nr 56 ≤ i → t.nm i = writes i ∧ t.rm i = s.rm i),
    SchedulerLedgerContents t (ledgerEraseRow row slot index)
      (Function.update nodes slot ((nodes slot).erase (s.nr 44))))) ∧
  ((∀ (leading : List ArithmeticInstruction) (before after : List ℕ)
    (target : ℕ) (s : ArithmeticState) (hp : s.pc = leading.length) (hh : s.halted = false)
    (hSaved : s.nr 54 = target) (hBefore : ∀ t ∈ before, t < target),
    let p := leading ++ resumeDispatchCode leading.length (before ++ target :: after)
    let u := (arithmeticStep p)^[2 * before.length + 3] s
    u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
      u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerSelectPiece pre.length ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := pieceContextAddress s.machine (s.machine.nr 27)
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+16 ∧ t.machine.halted = false ∧ t.machine.nr 4 = address ∧
      t.machine.nr 26 = s.machine.nm address ∧ t.machine.nr 1 = s.machine.nm address ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      (∀ j, 8 < j → j ≠ 26 → j ≠ 27 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let link := s.machine.nr 45+s.machine.nr 41
    let first := s.machine.nm link
    let pc' := if first ≤ s.machine.nr 45 then pre.length+81 else pre.length+3
    let regs := Function.update (Function.update s.machine.nr 46 link) 44 first
    let t := (onlineStep P n m 0 T ε G false S ω)^[3] s
    t = {s with machine := {s.machine with pc := pc',nr := regs},work := s.work+3}) ∧
  (∀ (pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ schedulerContinueFrameCode dispatch ++ post
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := dispatch,nr := Function.update s.machine.nr 1 1},work := s.work+2}) ∧
  (∀ (P pre post : OnlineProgram) (before after : List ℕ) (target n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (resumeDispatchCode pre.length (before++target::after)).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (saved : s.machine.nr 54 = target) (smaller : ∀ address ∈ before, address < target),
    let ticks := 2*before.length+3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j ≠ 55, t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ (schedulerMountCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stored : StoredChild regs s.machine child) (supported : RegistersSupported regs (activeChildState s.machine 0)),
    let ticks := 24+regs.length*(4*s.machine.nr 2+11)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+24+14*regs.length ∧ t.machine.halted = false ∧ activeChildState t.machine child.pc = child ∧
    (∀ j : Fin 9, t.machine.nr (childMetadataRegisters[j.val]'j.isLt) = s.machine.nm (metadataHead s.machine+j.val)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T childPC : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (schedulerParkCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56),
    let ticks := regs.length*(4*s.machine.nr 2+11)+24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+14*regs.length+24 ∧ t.machine.halted = false ∧
    StoredChild regs t.machine (activeChildState s.machine childPC) ∧
    (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) = s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j → t.machine.nr j = s.machine.nr j) ∧
    (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ i, 0 < s.machine.nr 1 → (∀ k, i ≠ 8*k+5) →
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i) ∧
    (∀ i, 0 < s.machine.nr 1 →
      let a := ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i
      a < s.machine.nr 40 → t.machine.nm a = s.machine.nm a) ∧
    (∀ ctx < 2^s.machine.nr 2, ctx ≠ s.machine.nr 1 → 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre childDeletionCode post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    {cn cm : ℕ} {η : ℝ} {birth : Graph} {message : EncodedUpdate}
    (input : ChildInputArrays s.machine cn cm η birth message)
    (separate : s.machine.nr 17+s.machine.nr 21 ≤ s.machine.nr 19) (room : s.machine.nr 19+2 ≤ s.machine.nr 56),
    let t := (onlineStep P n m 0 T ε G false S ω)^[6] s
    t = {s with machine := t.machine,work := s.work+6} ∧ t.machine.pc = pre.length+6 ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ i, i < s.machine.nr 19 ∨ s.machine.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.machine.nr j = s.machine.nr j))) ∧
  ((∀ {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s : InteractionState}
    (ready : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s),
    ∃ fuel, decodeEdits (fuel+1) (rows.drop (rows.length-frameRecordCount (edit::rest))) = some (edit::rest)) ∧
  (∀ (s : ArithmeticState) (childPC fuel i key : ℕ)
    (rows : Graph) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit)
    (decoded : decodeEdits (fuel+1) (rows.drop i) = some (.create key parents edges::rest))
    (buffer : readOutput (activeChildState s childPC) = rows)
    (cursor : s.nr 28 = physicalChildCell s (3*(i+2)+1)) (stride : s.nr 12 = 2*2^s.nr 2)
    (labels : s.nr 10 = parents.length) (count : s.nr 11 = edges.length)
    (room : s.nr 58+childInputCells parents.length edges.length ≤ s.nr 56),
    SchedulerBirthPayload s parents edges) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length+122) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧
    t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length+98) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27))
    let ticks := 4*s.machine.nr 2+18+(if mark = 0 then 2 else 3)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 50 then pre.length+122 else birth) ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e dims : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 2)
    (dimensions : (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u)
    let ticks := (4*s.machine.nr 2+18+(if mark = 0 then 2 else 3))+28
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 60 then pre.length+122 else birth) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
    t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1) ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 12 = s.machine.nr 12 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 1),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u)
    let ticks := (4*s.machine.nr 2+18+(if mark = 0 then 2 else 3))+18
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 60 then pre.length else erase) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j))) ∧
  ((∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (selected : PieceBatch) (member : selected ∈ batches) (id : ℕ)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (resolved : nextRows = Function.update live.rows (live.slot selected.start.key)
      (fun i => (readOutput child.machine)[i]?.bind (contractedRow selected.checkpoint)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = live.slot k)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (delivered : child.G = (eraseFromPiece selected.checkpoint id).live)
    (stored : StoredChild regs (atContext t (live.slot selected.start.key)) child.machine)
    (otherStored : ∀ b ∈ batches, b.start.key ≠ selected.start.key →
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (live.slot selected.start.key))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, b.start.key ≠ selected.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)),
    ∃ updated : SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge selected.start.key id)) t,
      updated.slot = live.slot ∧
      updated.paused = Function.update live.paused selected.start.key child ∧
      updated.rows = nextRows ∧ updated.nodes = nextNodes ∧
      updated.buffers = fun k =>
        let previous := Function.update live.buffers selected.start.key buffer k
        { previous with
          nm := t.nm
          rm := t.rm
          nr := Function.update previous.nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (key : ℕ) (parents : List ℕ) (edges : Graph)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (fresh : ∀ b ∈ batches, b.start.key ≠ key)
    (resolved : nextRows = Function.update live.rows (s.nr 59)
      (fun i => (readOutput child.machine)[i]?.bind (projectLedgerEdge parents)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = Function.update live.slot key (s.nr 59) k)
    (next : t.nr 59 = s.nr 59+1) (room : t.nr 59 ≤ 2^t.nr 2) (positive : 2 ≤ s.nr 59)
    (delivered : child.G = edges)
    (stored : StoredChild regs (atContext t (s.nr 59)) child.machine)
    (otherStored : ∀ b ∈ batches,
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (s.nr 59))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)),
    ∃ updated : SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t,
      updated.slot = Function.update live.slot key (s.nr 59) ∧
      updated.paused = Function.update live.paused key child ∧
      updated.rows = nextRows ∧ updated.nodes = nextNodes ∧
      updated.buffers = fun k =>
        let previous := Function.update live.buffers key buffer k
        { previous with
          nm := t.nm
          rm := t.rm
          nr := Function.update previous.nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (P : OnlineProgram) (B : ResourceBounds)
    (C φ ε A : ℝ) (n m maxBirth : ℕ) (frame : Snapshot)
    (visible : frame.H = readOutput s) (valid : ValidGraph n frame.G)
    (decomp : ValidDecomposition C φ n m frame.G (batches.map PieceBatch.checkpoint))
    (child : ∀ b ∈ batches, Nonempty (ChildCheckpoint P B maxBirth (ε*φ^5/(2*C^2)) b.checkpoint
      (readOutput (live.paused b.start.key).machine)))
    (uniformSize : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels),
    Nonempty (DenseFrameAssembly C φ ε A n m frame)) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (removed : PieceBatch) (member : removed ∈ batches)
    (table : ∀ key, t.nm (pieceContextAddress t key) =
      if key = removed.start.key then 0 else live.slot key)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (images : ∀ ctx < 2^s.nr 2, 0 < ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i)
    (metadata : ∀ b ∈ batches, b.start.key ≠ removed.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot b.start.key))+j.val))
    (ledger : SchedulerLedgerContents t
      (Function.update live.rows (live.slot removed.start.key) (fun _ => none))
      (Function.update live.nodes (live.slot removed.start.key) [])),
    ∃ updated : SchedulerLiveLedger regs (advancePieceBatches batches (.remove removed.start.key)) t,
      updated.slot = Function.update live.slot removed.start.key 0 ∧
      updated.paused = live.paused ∧
      updated.rows = Function.update live.rows (live.slot removed.start.key) (fun _ => none) ∧
      updated.nodes = Function.update live.nodes (live.slot removed.start.key) [] ∧
      updated.buffers = fun k =>
        { live.buffers k with
          nm := t.nm
          rm := t.rm
          nr := Function.update (live.buffers k).nr 56 (t.nr 56) })) ∧
  ((∀ {s t : ArithmeticState}
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56) (allocation : t.nr 59 = s.nr 59)
    (metadata : t.nr 57 = s.nr 57) (logStride : t.nr 41 = s.nr 41) (tag : t.nr 63 = s.nr 63)
    (inputCursor : t.nr 58 = s.nr 58)
    (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (calibration : SchedulerCalibrationFrame s t),
    SchedulerAdministrativeFrame s t) ∧
  (∀ {s t : ArithmeticState} (key value : ℕ)
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56) (allocation : t.nr 59 = s.nr 59)
    (metadata : t.nr 57 = s.nr 57) (logStride : t.nr 41 = s.nr 41) (tag : t.nr 63 = s.nr 63)
    (inputCursor : t.nr 58 = s.nr 58)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
    (real : t.rm = s.rm) (calibration : SchedulerCalibrationFrame s t),
    SchedulerAdministrativeFrame s t) ∧
  (∀ {s q t : ArithmeticState}
    (first : SchedulerAdministrativeFrame s q) (second : SchedulerAdministrativeFrame q t)
    (count : q.nm 0 ≤ s.nm 0),
    SchedulerAdministrativeFrame s t) ∧
  (∀ {regs : List (Bool × ℕ)} {s t : ArithmeticState}
    {batches : List PieceBatch} {key : ℕ} {rest : List PieceEdit}
    (old : SchedulerLiveLedger regs batches s)
    (next : SchedulerLiveLedger regs (advancePieceBatches batches (.remove key)) t)
    (slots : ∀ other, other ≠ key → next.slot other = old.slot other)
    (nodes : ∀ ctx, ctx ≠ old.slot key → next.nodes ctx = old.nodes ctx),
    old.retirementRows (.remove key::rest) =
      (if old.slot key = 0 then 0 else (old.nodes (old.slot key)).length) + next.retirementRows rest) ∧
  (∀ {regs : List (Bool × ℕ)} {s t : ArithmeticState}
    {before after : List PieceBatch} {edit : PieceEdit} {rest : List PieceEdit}
    (old : SchedulerLiveLedger regs before s) (next : SchedulerLiveLedger regs after t)
    (same : after = before) (slots : next.slot = old.slot) (nodes : next.nodes = old.nodes)
    (other : ∀ key, edit ≠ .remove key),
    old.retirementRows (edit::rest) = next.retirementRows rest) ∧
  (∀ {regs : List (Bool × ℕ)} {s : ArithmeticState}
    {bs cs : List PieceBatch} (same : bs = cs) (ledger : SchedulerLiveLedger regs bs s),
    let target : SchedulerLiveLedger regs cs s := same ▸ ledger
    target.paused = ledger.paused ∧ target.slot = ledger.slot ∧ target.nodes = ledger.nodes)) ∧
  ((∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes nextNodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (edge : Edge) (fits : slot < 2^s.nr 2) (fresh : row slot index = none)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (output : readOutput t = readOutput s ++ [edge])
    (positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (owners : ∀ i < s.nm 0, t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)) =
      s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)))
    (ownerNew : t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)) =
      ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (cycles : ∀ ctx, 2 ≤ ctx → ctx < s.nr 59 →
      let head := ledgerRowAddress (s.nr 2) (s.nr 56) ctx 0 0
      (head::nextNodes ctx).Nodup ∧ LedgerCycle t.nm (8*2^s.nr 2) head (nextNodes ctx) ∧
      (∀ i, ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0 ∈ nextNodes ctx ↔
        (ledgerInsertRow row slot index edge ctx i).isSome = true) ∧
      (∀ addr ∈ nextNodes ctx, ∃ i, addr = ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0)),
    SchedulerLedgerContents t (ledgerInsertRow row slot index edge) nextNodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (roomSlots : s.nr 59 ≤ 2^s.nr 2)
    (fresh : row slot index = none)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (headAt : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0)
    (stride : s.nr 41 = 8*2^s.nr 2)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (output : readOutput t = readOutput s ++ [cachedRow s])
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (changes : let p := s.nr 44
      let h := s.nr 45
      let d := s.nr 41
      let neighbor := s.nm (h+d)
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let indexed := Function.update (Function.update s.nm p (s.nm 0+1)) (owner (s.nm 0+1)) p
      let linked := Function.update (Function.update (Function.update (Function.update
        indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
      ∀ a, s.nr 56 ≤ a → t.nm a = linked a ∧ t.rm a = s.rm a),
    SchedulerLedgerContents t (ledgerInsertRow row slot index (cachedRow s))
      (Function.update nodes slot (s.nr 44::nodes slot)))) ∧
  ((∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (position : ℕ)
    (layout : P = pre ++ (eraseLedgerOutputCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (ready : SchedulerEraseRow s.machine position),
    let ticks := 8*s.machine.nr 2+71
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let p := s.machine.nr 44
    let d := s.machine.nr 41
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let tail := s.machine.nm (owner (s.machine.nm 0))
    let next := s.machine.nm (p+d)
    let prev := s.machine.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.machine.nm (owner (position+1)) tail)
      tail (position+1)) p 0
    let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length+77 ∧ t.machine.halted = false ∧
    t.machine.nm 0 = s.machine.nm 0-1 ∧
    (∀ i < t.machine.nm 0, (readOutput t.machine)[i]? = (readOutput s.machine)[if i = position then s.machine.nm 0-1 else i]?) ∧
    (∀ i, 3*s.machine.nm 0 < i → t.machine.nm i = writes i ∧ t.machine.rm i = s.machine.rm i) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) owner t.machine ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (appendLedgerOutputCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (room : 3*(s.machine.nm 0+1) < s.machine.nr 56) (stride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (node : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 44))
    (head : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 45))
    (next : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm (s.machine.nr 45+s.machine.nr 41)))
    (fresh : s.machine.nm (s.machine.nr 44) = 0)
    (packed : LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56))
      (ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)) s.machine),
    let ticks := 4*s.machine.nr 2+47
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let p := s.machine.nr 44
    let h := s.machine.nr 45
    let d := s.machine.nr 41
    let neighbor := s.machine.nm (h+d)
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let indexed := Function.update (Function.update s.machine.nm p (s.machine.nm 0+1)) (owner (s.machine.nm 0+1)) p
    let linked := Function.update (Function.update (Function.update (Function.update
      indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+50 ∧ t.machine.halted = false ∧
    readOutput t.machine = readOutput s.machine ++ [cachedRow s.machine] ∧
    (∀ a, 3*(s.machine.nm 0+1) < a → t.machine.nm a = linked a ∧ t.machine.rm a = s.machine.rm a) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) owner t.machine ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (position : ℕ)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (above : s.machine.nr 45 < s.machine.nm (s.machine.nr 45+s.machine.nr 41))
    (ready : SchedulerEraseRow {s.machine with
      nr := Function.update (Function.update s.machine.nr 46 (s.machine.nr 45+s.machine.nr 41)) 44
        (s.machine.nm (s.machine.nr 45+s.machine.nr 41))} position),
    let ticks := 8*s.machine.nr 2+75
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let d := s.machine.nr 41
    let p := s.machine.nm (s.machine.nr 45+d)
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let tail := s.machine.nm (owner (s.machine.nm 0))
    let next := s.machine.nm (p+d)
    let prev := s.machine.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.machine.nm (owner (position+1)) tail)
      tail (position+1)) p 0
    let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧ t.machine.halted = false ∧
    t.machine.nm 0 = s.machine.nm 0-1 ∧
    (∀ i < t.machine.nm 0, (readOutput t.machine)[i]? = (readOutput s.machine)[if i = position then s.machine.nm 0-1 else i]?) ∧
    (∀ i, 3*s.machine.nm 0 < i → t.machine.nm i = writes i ∧ t.machine.rm i = s.machine.rm i) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) (ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)) t.machine ∧
    (∀ j, j ∈ ([1,2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nm (s.machine.nr 45+s.machine.nr 41) = s.machine.nr 45),
    let nr := Function.update (Function.update (Function.update s.machine.nr 46 (s.machine.nr 45+s.machine.nr 41))
      44 (s.machine.nr 45)) 1 1
    (onlineStep P n m 0 T ε G false S ω)^[5] s =
      {s with machine := {s.machine with pc := dispatch,nr := nr},work := s.work+5})) ∧
  ((∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.remove key::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.remove key::rest)),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+56,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
      (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
      t.machine.nm = (if lastRemovalRank key (.remove key::rest) = frameRecordCount (.remove key::rest) then
        Function.update s.machine.nm (frameRemovalAddress bits floor key) 0 else s.machine.nm) ∧
      t.machine.rm = s.machine.rm ∧ t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
      t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.create key parents edges::rest))
    (later : PieceEdit.remove key ∈ rest),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 8*bits+62
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
    (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+48
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = birth ∧ t.machine.halted = false ∧
    SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = root ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
    t.machine.nr 12 = 2*2^bits ∧
    t.machine.nr 28 + (parents.length+edges.length)*(3*t.machine.nr 12) =
      physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+38
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = erase ∧ t.machine.halted = false ∧
    t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧ t.machine.nr 60 = frameRecordCount rest ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j))) ∧
  ((∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (rows : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (slot index : ℕ) (rest : List ℕ)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (roomSlots : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (head : s.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0)
    (first : nodes slot = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot (index+1) 0::rest)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56),
    let ticks := 8*s.machine.nr 2+75
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length ∧ t.machine.halted = false ∧ t.machine.nm 0 = s.machine.nm 0-1 ∧
    SchedulerLedgerContents t.machine (ledgerEraseRow rows slot index) (Function.update nodes slot rest) ∧
    PackedLedgerFrame s.machine t.machine (s.machine.nm 0) ∧
    (∀ j, j ∈ ([1,2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (slot : ℕ) (suffix : List ℕ) (s : InteractionState) (rows : ℕ → ℕ → Option Edge)
    (nodes : ℕ → List ℕ) (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (roomSlots : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (head : s.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0)
    (ring : nodes slot = suffix) (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56),
    let ticks := 5+suffix.length*(8*s.machine.nr 2+75)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧
    SchedulerLedgerContents t.machine (Function.update rows slot (fun _ => none)) (Function.update nodes slot []) ∧
    PackedLedgerFrame s.machine t.machine (s.machine.nm 0) ∧ t.machine.nm 0 ≤ s.machine.nm 0 ∧
    (∀ j, j ∈ ([2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j))) ∧
  ((∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (tracker : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (notRemoval : ∀ key, edit ≠ .remove key)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows tracker (edit::rest) s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ 4*bits+41,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameScan tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot ∧
        next.pieces.nodes = ready.pieces.nodes) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (rows : Graph) (edits : List PieceEdit) (ranks : ℕ → ℕ) (pieces : List PieceBatch) (s : InteractionState)
    (decode : decodeEdits rows.length rows = some edits)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows ⟨0,ranks,pieces⟩ [] s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*bits+25
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    (∃ next : SchedulerPassInvariant regs replay childPC bits root floor rows ⟨frameRecordCount edits,ranks,pieces⟩ edits t,
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
    t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (tracker : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows tracker (edit::rest) s)
    (ranks : tracker.ranks = fun k => lastRemovalRank k (edit::rest))
    (skip : match edit with
      | .remove _ => True
      | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest)
    (active : 0 < root) (fits : root < 2^bits)
    (space : 3*s.machine.nm 0 < floor)
    (metadataBound : ∀ b ∈ tracker.batches, metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+62,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameReplay tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
      (advanceFrameReplay tracker edit).ranks = (fun k => lastRemovalRank k rest) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine)) ∧
  ((∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 12*s.machine.nr 2+39
    let dir := pieceContextAddress s.machine (s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+48 ∧ t.machine.halted = false ∧
    t.machine.nr 1 = s.machine.nm dir ∧
    t.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm dir) 0 0 ∧
    t.machine.nm = Function.update s.machine.nm dir 0 ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([2,12,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (rows : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (slot : ℕ)
    (layout : P = pre ++ schedulerRetireCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (lookup : s.machine.nm (pieceContextAddress s.machine (s.machine.nr 27)) = slot)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (fits : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56),
    let ticks := (5+(nodes slot).length*(8*s.machine.nr 2+75))+(12*s.machine.nr 2+39)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧
    SchedulerLedgerContents t.machine (Function.update rows slot (fun _ => none)) (Function.update nodes slot []) ∧
    (∀ key, t.machine.nm (pieceContextAddress s.machine key) =
      (if key = s.machine.nr 27 then 0 else s.machine.nm (pieceContextAddress s.machine key))) ∧
    (∀ key, t.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) =
      s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key)) ∧
    (∀ j, j ∈ ([2,12,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ ctx < 2^s.machine.nr 2, 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
    (∀ i, 3*s.machine.nm 0 < i → i < s.machine.nr 56 →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i))) ∧
  (∀ (P scanPre scanPost retirePre retirePost : OnlineProgram)
    (replay childPC bits floor n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (rows : Graph) (tracker : FrameScanState) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (scanLayout : P = scanPre ++ (schedulerFramePrepassCode scanPre.length retirePre.length replay).map .core ++ scanPost)
    (retireLayout : P = retirePre ++ schedulerRetireCode retirePre.length scanPre.length ++ retirePost)
    (rootFits : 1 < 2^bits)
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows tracker (.remove key::rest) s)
    (stride : s.machine.nr 41 = 8*2^bits) (space : 3*s.machine.nm 0 < floor)
    (metadataRoom : ∀ ctx < 2^bits, 3*s.machine.nm 0 < s.machine.nr 57+9*ctx ∧ s.machine.nr 57+9*ctx+9 ≤ floor),
    let ctx := ready.pieces.slot key
    let cost := 8*bits+52+(if ctx = 0 then 0 else 12*bits+44+(ready.pieces.nodes ctx).length*(8*bits+75))
    ∃ ticks ≤ cost,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan tracker (.remove key)) rest t,
        next.pieces.paused = ready.pieces.paused ∧
        (∀ other, other ≠ key → next.pieces.slot other = ready.pieces.slot other) ∧
        (∀ ctx, ctx ≠ ready.pieces.slot key → next.pieces.nodes ctx = ready.pieces.nodes ctx)) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine) ∧
  (∀ (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (publish erase birth childPC bits floor slots n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (edits : List PieceEdit)
    (batches : List PieceBatch) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (scanLayout : P = scanPre ++
      (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core ++ scanPost)
    (retireLayout : P = retirePre ++ schedulerRetireCode retirePre.length scanPre.length ++ retirePost)
    (replayLayout : P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erase birth).map .core ++ replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length publish erase birth).length)
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (initial : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (scanExtra : ∀ scan suffix q, (Fin (slots+1) → BucketTape) →
      SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan suffix q → Prop)
    (replayExtra : ∀ scan suffix q, (Fin (slots+1) → BucketTape) →
      SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan suffix q → Prop)
    (extraInitial : scanExtra ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s tapes initial)
    (replaySpace : ∀ scan edit rest q unread
      (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      replayExtra scan (edit::rest) q unread ready → 3*q.machine.nm 0 < floor)
    (metadataSpace : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      replayExtra scan (edit::rest) q unread state →
      ∀ b ∈ scan.batches, metadataHead (atContext q.machine (state.pieces.slot b.start.key))+9 ≤ floor)
    (scanSpace : ∀ scan key rest q unread
      (state : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan (.remove key::rest) q),
      scanExtra scan (.remove key::rest) q unread state →
      let ctx := state.pieces.slot key
      q.machine.nr 41 = 8*2^bits ∧ 3*q.machine.nm 0 < floor ∧
      (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor))
    (extraScan : ∀ scan edit rest q unread ticks ready,
      scanExtra scan (edit::rest) q unread ready →
      ticks ≤ (match edit with
        | .remove key =>
          let ctx := ready.pieces.slot key
          8*bits+52+(if ctx = 0 then 0 else 12*bits+44+(ready.pieces.nodes ctx).length*(8*bits+75))
        | _ => 4*bits+41) →
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan scan edit) rest t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+ticks → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      (∀ key, (match edit with | .remove other => key ≠ other | _ => True) →
        next.pieces.slot key = ready.pieces.slot key) →
      ready.pieces.retirementRows (edit::rest) = next.pieces.retirementRows rest +
        (match edit with
          | .remove key => if ready.pieces.slot key = 0 then 0 else (ready.pieces.nodes (ready.pieces.slot key)).length
          | _ => 0) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      scanExtra (advanceFrameScan scan edit) rest t unread next)
    (extraRestart : ∀ ranks survivors q unread ready,
      scanExtra ⟨0,ranks,survivors⟩ [] q unread ready →
      let t := (onlineStep P n m 0 T ε G false S ω)^[8*bits+25] q
      ∀ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows ⟨frameRecordCount edits,ranks,survivors⟩ edits t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+(8*bits+25) → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      next.pieces.slot = ready.pieces.slot →
      (∀ i < 8*bits+25, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      replayExtra ⟨frameRecordCount edits,ranks,survivors⟩ edits t unread next)
    (extraSkip : ∀ scan edit rest q unread ticks ready,
      replayExtra scan (edit::rest) q unread ready →
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      (match edit with | .remove _ => True | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest) →
      ticks ≤ 8*bits+62 →
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows (advanceFrameReplay scan edit) rest t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+ticks → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      next.pieces.slot = ready.pieces.slot →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      replayExtra (advanceFrameReplay scan edit) rest t unread next)
    (activate : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun q => popActivationTape (schedulerActiveSlot slots q))
      ∀ scan edit rest q unread ready,
      replayExtra scan (edit::rest) q unread ready →
      edit ∈ edits →
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∃ ticks, let t := routed^[ticks] (q,unread)
        ∃ next, replayExtra (advanceFrameReplay scan edit) rest t.1 t.2 next ∧ t.1.outputs = q.outputs ∧ t.1.G = q.G),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks, let t := routed^[ticks] (s,tapes)
      ∃ next, replayExtra ⟨0,(fun _ => 0),edits.foldl advancePieceBatches batches⟩ [] t.1 t.2 next ∧
      t.1.outputs = s.outputs ∧ t.1.G = s.G) :=
  ⟨@AdaptiveRefresh.Main.Reduction.scheduler_ledger_row_erase_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_frame_handler_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_replay_header_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_ledger_edit_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_administrative_frame_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_ledger_row_append_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_packed_ledger_execution_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_replay_edit_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_retirement_loop_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_administrative_pass_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_retire_piece_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_prepass_retirement,
    @AdaptiveRefresh.Main.Reduction.scheduler_execute_normalized_frame⟩

#print axioms solution
