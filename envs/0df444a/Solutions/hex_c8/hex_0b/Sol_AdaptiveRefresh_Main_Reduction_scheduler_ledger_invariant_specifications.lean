-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_ledger_invariant_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T07:51:49.976134+00:00
-- url     : https://prove2.me/submissions/631d6c98-9f4f-4103-9df7-023d0251f5d6

import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_20.hex_a8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_output_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem ledgerInvariantImported_ledgerRowAddress_add_field : (∀ (b offset slot index field : ℕ),
    ledgerRowAddress b offset slot index 0 + field*(8*2^b) =
      ledgerRowAddress b offset slot index field) :=
  scheduler_ledger_specifications.2.2.2.2.2.1

private theorem ledgerInvariantImported_ledger_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

private theorem ledgerInvariantImported_ledger_tables_disjoint : (∀ (b offset slot index field pos i key : ℕ),
    ledgerRowAddress b offset slot index field ≠ ledgerOwnerAddress b offset pos ∧
    ledgerRowAddress b offset slot index field ≠ ledgerLogAddress b offset i ∧
    ledgerOwnerAddress b offset pos ≠ ledgerLogAddress b offset i ∧
    ledgerRowAddress b offset slot index field ≠ contextAddress b 0 (offset+4*key)) :=
  scheduler_ledger_specifications.2.1

private theorem ledgerInvariantImported_ledgerRowAddress_injective : (∀ {b offset slot index field slot' index' field' : ℕ}
    (hs : slot < 2^b) (ht : slot' < 2^b) (hf : field < 4) (hg : field' < 4)
    (eq : ledgerRowAddress b offset slot index field = ledgerRowAddress b offset slot' index' field'),
    slot = slot' ∧ index = index' ∧ field = field') :=
  scheduler_ledger_specifications.1

private theorem ledgerInvariantImported_ledgerCycle_first : (∀ (mem : ℕ → ℕ) (stride head : ℕ) (nodes : List ℕ)
    (cycle : LedgerCycle mem stride head nodes),
    mem (head+stride) = nodes.headD head) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ledgerInvariantImported_LedgerCycle_neighbors : (∀ {mem : ℕ → ℕ} {stride head node : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes) (inside : node ∈ nodes),
    mem (node+stride) ∈ head::nodes ∧ mem (node+stride+stride) ∈ head::nodes) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ledgerInvariantImported_LedgerCycle_congr : (∀ {mem next : ℕ → ℕ} {stride head : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (same : ∀ node ∈ head::nodes, next (node+stride) = mem (node+stride) ∧
      next (node+stride+stride) = mem (node+stride+stride)),
    LedgerCycle next stride head nodes) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ledgerInvariantImported_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

private theorem PackedLedgerFrame.unchanged {s t : ArithmeticState} {height : ℕ}
    (nat : t.nm = s.nm) (real : t.rm = s.rm) : PackedLedgerFrame s t height := by
  constructor <;> intros <;> simp only [nat,real, and_self]

private theorem PackedLedgerFrame.trans {s t u : ArithmeticState} {old new : ℕ}
    (first : PackedLedgerFrame s t old) (next : PackedLedgerFrame t u new)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) :
    PackedLedgerFrame s u (max old new) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i above below
    have one := first.arrays i (by omega) below
    have two := next.arrays i (by omega) (by rwa [floor])
    exact ⟨two.1.trans one.1,two.2.trans one.2⟩
  · intro ctx inside live i
    have one := first.child ctx inside live i
    have two := next.child ctx (by rwa [bits]) live i
    rw [bits,floor] at two
    exact ⟨two.1.trans one.1,two.2.trans one.2⟩
  · intro i
    have two := next.log i
    rw [bits,floor] at two
    exact two.trans (first.log i)
  · intro i allowed
    have two := next.coordinator i allowed
    rw [bits,floor] at two
    exact ⟨two.1.trans (first.coordinator i allowed).1,two.2.trans (first.coordinator i allowed).2⟩

private theorem PackedLedgerFrame.weaken {s t : ArithmeticState} {old new : ℕ}
    (frame : PackedLedgerFrame s t old) (h : old ≤ new) : PackedLedgerFrame s t new :=
  ⟨fun i hi low => frame.arrays i (by omega) low,frame.child,frame.log,frame.coordinator⟩

private def isLedgerWrite (s : ArithmeticState) (addr : ℕ) : Prop :=
  (∃ ctx index field, addr = ledgerRowAddress (s.nr 2) (s.nr 56) ctx index field) ∨
    ∃ pos, addr = ledgerOwnerAddress (s.nr 2) (s.nr 56) pos

private theorem isLedgerWrite_node (s : ArithmeticState) (addr field : ℕ)
    (node : LedgerNode (s.nr 2) (s.nr 56) addr) :
    isLedgerWrite s (addr+field*(8*2^s.nr 2)) := by
  obtain ⟨ctx,index,_,rfl⟩ := node
  exact Or.inl ⟨ctx,index,field,ledgerInvariantImported_ledgerRowAddress_add_field _ _ _ _ _⟩

private theorem PackedLedgerFrame.of_writes {s t : ArithmeticState} {height : ℕ} {writes : ℕ → ℕ}
    (room : 3*height < s.nr 56)
    (physical : ∀ i, 3*height < i → t.nm i = writes i ∧ t.rm i = s.rm i)
    (only : ∀ a, ¬ isLedgerWrite s a → writes a = s.nm a) : PackedLedgerFrame s t height := by
  have away (a : ℕ) (above : 3*height < a) (separate : ¬ isLedgerWrite s a) :
      t.nm a = s.nm a ∧ t.rm a = s.rm a :=
    ⟨(physical a above).1.trans (only a separate),(physical a above).2⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro a above below
    apply away a above
    rintro (⟨ctx,index,field,rfl⟩|⟨pos,rfl⟩)
    · apply Nat.not_le_of_gt below
      unfold ledgerRowAddress
      exact ledgerInvariantImported_ledger_address_outside_io (by omega)
    · apply Nat.not_le_of_gt below
      unfold ledgerOwnerAddress
      exact ledgerInvariantImported_ledger_address_outside_io (by omega)
  · intro ctx small positive i
    let addr := contextAddress (s.nr 2) ctx (s.nr 56+i)
    have above : s.nr 56 ≤ addr := by
      unfold addr contextAddress
      have := Nat.le_mul_of_pos_right (s.nr 56+i) (show 0 < 2^s.nr 2 by positivity)
      omega
    change t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr
    apply away addr (room.trans_le above)
    have zero : 0 < 2^s.nr 2 := by positivity
    rintro (⟨slot,index,field,h⟩|⟨pos,h⟩)
    · exact (Nat.ne_of_gt positive) (ledgerInvariantImported_contextAddress_injective small zero h).1
    · exact (Nat.ne_of_gt positive) (ledgerInvariantImported_contextAddress_injective small zero h).1
  · intro i
    have above : s.nr 56 ≤ ledgerLogAddress (s.nr 2) (s.nr 56) i := by
      unfold ledgerLogAddress
      exact ledgerInvariantImported_ledger_address_outside_io (by omega)
    apply (away _ (room.trans_le above) ?_).1
    rintro (⟨slot,index,field,h⟩|⟨pos,h⟩)
    · exact (ledgerInvariantImported_ledger_tables_disjoint (s.nr 2) (s.nr 56) slot index field 0 i 0).2.1 h.symm
    · exact (ledgerInvariantImported_ledger_tables_disjoint (s.nr 2) (s.nr 56) 0 0 0 pos i 0).2.2.1 h.symm
  · intro i allowed
    let addr := contextAddress (s.nr 2) 0 (s.nr 56+i)
    change t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr
    have above : s.nr 56 ≤ addr := ledgerInvariantImported_ledger_address_outside_io (by omega)
    apply away addr (room.trans_le above)
    have zero : 0 < 2^s.nr 2 := by positivity
    rintro (⟨ctx,index,field,h⟩|⟨pos,h⟩)
    · have logical := (ledgerInvariantImported_contextAddress_injective zero zero h).2
      exact (allowed (4*contextAddress (s.nr 2) ctx index+field)).1 (by omega)
    · have logical := (ledgerInvariantImported_contextAddress_injective zero zero h).2
      exact (allowed pos).2 (by omega)

private theorem PackedLedgerFrame.erase {s t : ArithmeticState} {position : ℕ}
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
      ∀ a, 3*s.nm 0 < a → t.nm a = writes a ∧ t.rm a = s.rm a) :
    PackedLedgerFrame s t (s.nm 0) := by
  apply PackedLedgerFrame.of_writes ready.room physical
  intro a safe
  have p : isLedgerWrite s (s.nr 44) := by simpa using isLedgerWrite_node s _ 0 ready.node
  have last : isLedgerWrite s (s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))) := by
    simpa using isLedgerWrite_node s _ 0 ready.last
  have owner : isLedgerWrite s (ledgerOwnerAddress (s.nr 2) (s.nr 56) (position+1)) := Or.inr ⟨_,rfl⟩
  have prev : isLedgerWrite s (s.nm (s.nr 44+s.nr 41+s.nr 41)+s.nr 41) := by
    simpa only [one_mul,ready.stride] using isLedgerWrite_node s _ 1 ready.prev
  have next : isLedgerWrite s (s.nm (s.nr 44+s.nr 41)+s.nr 41+s.nr 41) := by
    simpa only [Nat.two_mul,Nat.add_assoc,ready.stride] using isLedgerWrite_node s _ 2 ready.next
  have ne (q : ℕ) (typed : isLedgerWrite s q) : a ≠ q := fun eq => safe (eq.symm ▸ typed)
  simp only [Function.update_of_ne (ne _ prev),Function.update_of_ne (ne _ next),Function.update_of_ne (ne _ p),
    Function.update_of_ne (ne _ last),Function.update_of_ne (ne _ owner)]

private theorem PackedLedgerFrame.append {s t : ArithmeticState}
    (room : 3*(s.nm 0+1) < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (head : LedgerNode (s.nr 2) (s.nr 56) (s.nr 45))
    (neighbor : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)))
    (physical : let p := s.nr 44
      let h := s.nr 45
      let d := s.nr 41
      let neighbor := s.nm (h+d)
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let indexed := Function.update (Function.update s.nm p (s.nm 0+1)) (owner (s.nm 0+1)) p
      let linked := Function.update (Function.update (Function.update (Function.update
        indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
      ∀ a, 3*(s.nm 0+1) < a → t.nm a = linked a ∧ t.rm a = s.rm a) :
    PackedLedgerFrame s t (s.nm 0+1) := by
  apply PackedLedgerFrame.of_writes room physical
  intro a safe
  have ne (q : ℕ) (typed : isLedgerWrite s q) : a ≠ q := fun eq => safe (eq.symm ▸ typed)
  have p : a ≠ s.nr 44 := ne _ (by simpa using isLedgerWrite_node s _ 0 node)
  have next : a ≠ s.nr 44+s.nr 41 := ne _ (by simpa [stride] using isLedgerWrite_node s _ 1 node)
  have prev : a ≠ s.nr 44+s.nr 41+s.nr 41 := ne _
    (by simpa [stride,Nat.two_mul,Nat.add_assoc] using isLedgerWrite_node s _ 2 node)
  have front : a ≠ s.nr 45+s.nr 41 := ne _ (by simpa [stride] using isLedgerWrite_node s _ 1 head)
  have back : a ≠ s.nm (s.nr 45+s.nr 41)+s.nr 41+s.nr 41 := ne _
    (by simpa [stride,Nat.two_mul,Nat.add_assoc] using isLedgerWrite_node s _ 2 neighbor)
  have owner : a ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1) := ne _ (Or.inr ⟨_,rfl⟩)
  simp only [Function.update_of_ne p,Function.update_of_ne owner,Function.update_of_ne next,
    Function.update_of_ne prev,Function.update_of_ne front,Function.update_of_ne back]

private theorem SchedulerLedgerContents.unchanged {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59) :
    SchedulerLedgerContents t row nodes := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [LedgerPositions,bits,floor,nat] using book.positions
  · simpa [bits,floor,nat,real,readOutput] using book.rows
  · simpa [bits,floor,nat] using book.owners
  · simpa [bits,floor,nextSlot,nat] using book.ring

private theorem SchedulerLedgerContents.preserve_coordinator {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (visible : readOutput t = readOutput s)
    (bank : ∀ i, (i % 8 = 1 ∨ i % 8 = 3) →
      contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i) :
    SchedulerLedgerContents t row nodes := by
  have count : t.nm 0 = s.nm 0 := by simpa [readOutput] using congrArg List.length visible
  have cell (ctx index field : ℕ) :
      t.nm (ledgerRowAddress (s.nr 2) (s.nr 56) ctx index field) =
        s.nm (ledgerRowAddress (s.nr 2) (s.nr 56) ctx index field) := by
    simpa [contextBankView,ledgerRowAddress,Nat.add_assoc] using
      bank (32*contextAddress (s.nr 2) ctx index+8*field+1) (Or.inl (by omega))
  have owner (i : ℕ) :
      t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) i) = s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) i) := by
    simpa [contextBankView,ledgerOwnerAddress,Nat.add_assoc] using bank (8*i+3) (Or.inr (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · intro addr i node
    rw [bits,floor] at node ⊢
    obtain ⟨ctx,index,fits,rfl⟩ := node
    rw [cell,owner,count]
    exact book.positions _ i ⟨ctx,index,fits,rfl⟩
  · intro ctx i small
    rw [bits] at small
    have old := book.rows ctx i small
    simp only [bits,floor]
    cases h : row ctx i with
    | none => simpa [h,cell] using old
    | some edge => simpa [h,cell,visible] using old
  · intro i hi
    rw [count] at hi
    obtain ⟨ctx,index,small,present,address⟩ := book.owners i hi
    exact ⟨ctx,index,by rwa [bits],present,by simpa [bits,floor,owner] using address⟩
  · intro ctx low high
    rw [nextSlot] at high
    obtain ⟨unique,circular,members,typed⟩ := book.ring ctx low high
    simp only [bits,floor]
    refine ⟨unique,ledgerInvariantImported_LedgerCycle_congr circular ?_,members,typed⟩
    intro a member
    obtain ⟨i,eq⟩ : ∃ i, a = ledgerRowAddress (s.nr 2) (s.nr 56) ctx i 0 := by
      rcases List.mem_cons.mp member with h | h
      · exact ⟨0,h⟩
      · obtain ⟨i,eq⟩ := typed a h
        exact ⟨i+1,eq⟩
    rw [eq]
    have one : ledgerRowAddress (s.nr 2) (s.nr 56) ctx i 0+8*2^s.nr 2 =
        ledgerRowAddress (s.nr 2) (s.nr 56) ctx i 1 := by
      simpa only [Nat.one_mul] using ledgerInvariantImported_ledgerRowAddress_add_field (s.nr 2) (s.nr 56) ctx i 1
    have two : ledgerRowAddress (s.nr 2) (s.nr 56) ctx i 0+(8*2^s.nr 2+8*2^s.nr 2) =
        ledgerRowAddress (s.nr 2) (s.nr 56) ctx i 2 := by
      simpa only [Nat.two_mul] using ledgerInvariantImported_ledgerRowAddress_add_field (s.nr 2) (s.nr 56) ctx i 2
    exact ⟨by rw [one]; exact cell ctx i 1,by rw [Nat.add_assoc,two]; exact cell ctx i 2⟩

private theorem SchedulerLedgerContents.after_child {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes) (frame : ChildRunFrame s t)
    (active : 0 < s.nr 1) (room : 3*s.nm 0 < s.nr 56) : SchedulerLedgerContents t row nodes := by
  apply book.preserve_coordinator (frame.control 2 (by decide)) (frame.control 56 (by decide)) (frame.control 59 (by decide))
  · have count := frame.natCell 0 (by omega)
    simp only [readOutput,count]
    apply List.map_congr_left
    intro i inside
    have small := List.mem_range.mp inside
    rw [frame.natCell (3*i+1) (by omega),frame.natCell (3*i+2) (by omega),
      frame.natCell (3*i+3) (by omega),frame.realCell i (by omega)]
  · intro i stored
    exact (frame.privateCell 0 (by positivity) (by omega) i (Or.inr (by intro k h; omega))).1

/-- For a live packed row, looking it up through the inverse table gives
the same edge as looking it up through the per-piece table. -/
private theorem SchedulerLedgerContents.owner_row {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (position slot index : ℕ) (inside : position < s.nm 0) (fits : slot < 2^s.nr 2)
    (owner : s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (position+1)) =
      ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0) :
    (readOutput s)[position]? = row slot index := by
  let addr := ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0
  have positive := (book.positions addr position ⟨slot,index+1,fits,rfl⟩).mpr ⟨inside,owner⟩
  have value := book.rows slot index fits
  cases h : row slot index with
  | none =>
    rw [h] at value
    change s.nm addr = 0 at value
    omega
  | some edge =>
    rw [h] at value
    obtain ⟨j,atJ,same⟩ := value
    change s.nm addr = j+1 at atJ
    rwa [show position = j by omega]

/-- Enumerating the same piece/index pairs in any order gives a
permutation of the visible graph, including repeated edge IDs. -/
private theorem SchedulerLedgerContents.perm_of_enumeration {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (keys : List (ℕ × ℕ)) (unique : keys.Nodup)
    (covers : ∀ k : ℕ × ℕ, k ∈ keys ↔ k.1 < 2^s.nr 2 ∧ (row k.1 k.2).isSome = true) :
    (readOutput s).Perm (keys.filterMap fun k => row k.1 k.2) := by
  classical
  let ptr (k : ℕ × ℕ) := ledgerRowAddress (s.nr 2) (s.nr 56) k.1 (k.2+1) 0
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
  have hasKey (i : Fin (s.nm 0)) :
      ∃ k : ℕ × ℕ, k ∈ keys ∧ s.nm (owner (i.val+1)) = ptr k := by
    obtain ⟨slot,index,small,present,key⟩ := book.owners i.val i.isLt
    exact ⟨(slot,index),(covers _).mpr ⟨small,present⟩,key⟩
  let key (i : Fin (s.nm 0)) := Classical.choose (hasKey i)
  have keyAt (i : Fin (s.nm 0)) := Classical.choose_spec (hasKey i)
  have decode (i : Fin (s.nm 0)) :
      (readOutput s)[i.val]? = row (key i).1 (key i).2 :=
    book.owner_row i.val (key i).1 (key i).2 i.isLt ((covers _).mp (keyAt i).1).1 (keyAt i).2
  have injective : Function.Injective key := by
    intro i j equal
    let a := ptr (key i)
    have aNode : LedgerNode (s.nr 2) (s.nr 56) a :=
      ⟨(key i).1,(key i).2+1,((covers _).mp (keyAt i).1).1,rfl⟩
    have first := (book.positions a i.val aNode).mpr ⟨i.isLt,(keyAt i).2⟩
    have second := (book.positions a j.val aNode).mpr ⟨j.isLt,(keyAt j).2.trans (congrArg ptr equal.symm)⟩
    exact Fin.ext (by omega)
  let packed := List.ofFn key
  have uniquePacked : packed.Nodup := by
    apply List.nodup_iff_getElem?_ne_getElem?.mpr
    intro i j order inJ hit
    have ii : i < s.nm 0 := by simpa [packed] using order.trans inJ
    have jj : j < s.nm 0 := by simpa [packed] using inJ
    have same : key ⟨i,ii⟩ = key ⟨j,jj⟩ := by
      rw [List.getElem?_eq_getElem (order.trans inJ),List.getElem?_eq_getElem inJ,Option.some.injEq] at hit
      simpa [packed] using hit
    exact (Nat.ne_of_lt order) (congrArg Fin.val (injective same))
  have perm : packed.Perm keys := by
    apply (List.perm_ext_iff_of_nodup uniquePacked unique).mpr
    intro k
    constructor
    · intro h
      obtain ⟨i,rfl⟩ : ∃ i, key i = k := by simpa [packed,List.mem_ofFn] using h
      exact (keyAt i).1
    · intro present
      obtain ⟨small,nonempty⟩ := (covers k).mp present
      have position := book.rows k.1 k.2 small
      cases h : row k.1 k.2 with
      | none => simp [h] at nonempty
      | some e =>
        rw [h] at position
        obtain ⟨i,value,edge⟩ := position
        have inside : i < s.nm 0 := by simpa [readOutput] using (List.getElem?_eq_some_iff.mp edge).1
        let j : Fin (s.nm 0) := ⟨i,inside⟩
        have ownerAt := ((book.positions (ptr k) i ⟨k.1,k.2+1,small,rfl⟩).mp value).2
        have same : ptr (key j) = ptr k := (keyAt j).2.symm.trans ownerAt
        have index := ledgerInvariantImported_ledgerRowAddress_injective ((covers _).mp (keyAt j).1).1 small (by decide) (by decide) same
        have equality : key j = k := Prod.ext index.1 (by have := index.2.1; omega)
        exact List.mem_ofFn.mpr ⟨j,equality⟩
  let edges := List.ofFn (fun i : Fin (s.nm 0) =>
    (readOutput s)[i.val]'(by simpa [readOutput] using i.isLt))
  have packedAsEdges : packed.filterMap (fun k => row k.1 k.2) = edges := by
    have mapEq : (fun i : Fin (s.nm 0) => row (key i).1 (key i).2) =
        (fun i => some ((readOutput s)[i.val]'(by simpa [readOutput] using i.isLt))) := by
      funext i
      rw [← decode i,List.getElem?_eq_getElem (by simpa [readOutput] using i.isLt)]
    rw [show packed.filterMap (fun k => row k.1 k.2) =
        (packed.map (fun k => row k.1 k.2)).filterMap id by simp [List.filterMap_map,Function.comp_def]]
    rw [show packed.map (fun k => row k.1 k.2) = List.ofFn (fun i => row (key i).1 (key i).2) by
      simp only [packed,List.map_ofFn,Function.comp_def],mapEq]
    have lifted : List.ofFn (fun i : Fin (s.nm 0) =>
        some ((readOutput s)[i.val]'(by simpa [readOutput] using i.isLt))) = edges.map some := by
      simp only [edges,List.map_ofFn,Function.comp_def]
    rw [lifted,List.filterMap_map]
    simp [Function.comp_def]
  have allEdges : edges = readOutput s := by
    apply List.ext_getElem
    · simp [edges,readOutput]
    · intro i h₁ h₂
      simp [edges]
  rw [← allEdges,← packedAsEdges]
  exact perm.filterMap _

/-- Distinct packed positions have distinct owner rows, even during a
reconciliation pass. This gives an arena bound from index support. -/
private theorem SchedulerLedgerContents.count_le {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slots height : ℕ) (bounded : ∀ slot i, (row slot i).isSome = true → slot < slots ∧ i < height) :
    s.nm 0 ≤ slots*height := by
  classical
  have witness (p : Fin (s.nm 0)) : ∃ r : Fin slots × Fin height,
      r.1.val < 2^s.nr 2 ∧
      s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (p.val+1)) =
        ledgerRowAddress (s.nr 2) (s.nr 56) r.1.val (r.2.val+1) 0 := by
    obtain ⟨slot,i,fits,present,position⟩ := book.owners p.val p.isLt
    obtain ⟨slotBound,rowBound⟩ := bounded slot i present
    exact ⟨(⟨slot,slotBound⟩,⟨i,rowBound⟩),fits,position⟩
  let code (p : Fin (s.nm 0)) := Classical.choose (witness p)
  have injective : Function.Injective code := by
    intro p q equal
    let address := ledgerRowAddress (s.nr 2) (s.nr 56) (code p).1.val ((code p).2.val+1) 0
    have pFits := (Classical.choose_spec (witness p)).1
    have typed : LedgerNode (s.nr 2) (s.nr 56) address := ⟨(code p).1.val,(code p).2.val+1,pFits,rfl⟩
    have forwardP := (book.positions address p.val typed).mpr ⟨p.isLt,(Classical.choose_spec (witness p)).2⟩
    have qOwner := (Classical.choose_spec (witness q)).2
    change s.nm _ = ledgerRowAddress _ _ (code q).1.val ((code q).2.val+1) 0 at qOwner
    rw [← equal] at qOwner
    have forwardQ := (book.positions address q.val typed).mpr ⟨q.isLt,qOwner⟩
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective code injective

private theorem SchedulerLedgerContents.erase_ready {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (fits : slot < 2^s.nr 2)
    (present : (row slot index).isSome = true)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (room : 3*s.nm 0 < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2) :
    ∃ position, SchedulerEraseRow s position := by
  let head := ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0
  have node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44) := ⟨slot,index+1,fits,pointer⟩
  have ring := book.ring slot allocated.1 allocated.2
  have member : s.nr 44 ∈ nodes slot := by rw [pointer]; exact (ring.2.2.1 index).mpr present
  have neighbor := ledgerInvariantImported_LedgerCycle_neighbors ring.2.1 member
  have isNode (a : ℕ) (h : a ∈ head::nodes slot) : LedgerNode (s.nr 2) (s.nr 56) a := by
    rcases List.mem_cons.mp h with exactHead | member
    · exact ⟨slot,0,fits,exactHead⟩
    · obtain ⟨j,equal⟩ := ring.2.2.2 a member
      exact ⟨slot,j+1,fits,equal⟩
  have rowPosition := book.rows slot index fits
  cases h : row slot index with
  | none => simp [h] at present
  | some edge =>
    rw [h] at rowPosition
    obtain ⟨position,indexed,visible⟩ := rowPosition
    have inside : position < s.nm 0 := by
      simpa [readOutput] using (List.getElem?_eq_some_iff.mp visible).1
    obtain ⟨lastSlot,lastIndex,lastFits,_,lastAt⟩ := book.owners (s.nm 0-1) (by omega)
    rw [show s.nm 0-1+1 = s.nm 0 by omega] at lastAt
    refine ⟨position,⟨by simpa [pointer] using indexed,inside,room,stride,node,
      ⟨lastSlot,lastIndex+1,lastFits,lastAt⟩,?_,?_,book.positions⟩⟩
    · rw [stride]
      exact isNode _ neighbor.1
    · rw [stride]
      exact isNode _ neighbor.2

private theorem SchedulerLedgerContents.append_ready {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (fits : slot < 2^s.nr 2)
    (vacant : row slot index = none)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (headAt : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0)
    (stride : s.nr 41 = 8*2^s.nr 2) :
    LedgerNode (s.nr 2) (s.nr 56) (s.nr 44) ∧ LedgerNode (s.nr 2) (s.nr 56) (s.nr 45) ∧
      LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)) ∧ s.nm (s.nr 44) = 0 := by
  refine ⟨⟨slot,index+1,fits,pointer⟩,⟨slot,0,fits,headAt⟩,?_,?_⟩
  · have ring := book.ring slot allocated.1 allocated.2
    have neighbor := ledgerInvariantImported_ledgerCycle_first _ _ _ _ ring.2.1
    rw [← headAt,← stride] at neighbor
    have member : s.nm (s.nr 45+s.nr 41) ∈ s.nr 45::nodes slot := by
      rw [neighbor]
      cases nodes slot <;> simp
    rcases List.mem_cons.mp member with sentinel | inside
    · exact ⟨slot,0,fits,sentinel.trans headAt⟩
    · obtain ⟨i,eq⟩ := ring.2.2.2 _ inside
      exact ⟨slot,i+1,fits,eq⟩
  · simpa [vacant,pointer] using book.rows slot index fits

open private contractedRow from Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant

private theorem liveLedgerImported_LedgerPositions_empty : (∀ (node : ℕ → Prop) (owner : ℕ → ℕ) (s : ArithmeticState)
    (count : s.nm 0 = 0) (zero : ∀ a, node a → s.nm a = 0),
    LedgerPositions node owner s) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem rowsAt_range {α : Type*} (data : List α) (limit : ℕ)
    (hLimit : data.length ≤ limit) :
    (List.range limit).filterMap (fun i => data[i]?) = data := by
  induction limit generalizing data with
  | zero =>
    cases data with
    | nil => rfl
    | cons a data => simp at hLimit
  | succ limit ih =>
    cases data with
    | nil => simp
    | cons a data =>
      rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      simpa [Function.comp_def] using congrArg (List.cons a) (ih data (by simpa using hLimit))

private theorem SchedulerLiveLedger.rows_bound {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (ledgerSlots rowCap : ℕ) (slots : s.nr 59 ≤ ledgerSlots)
    (rows : ∀ b ∈ batches, (readOutput (live.paused b.start.key).machine).length ≤ rowCap) :
    ∀ ctx i, (live.rows ctx i).isSome = true → ctx < ledgerSlots ∧ i < rowCap := by
  intro ctx i present
  have belongs : ∃ b ∈ batches, live.slot b.start.key = ctx := by
    by_contra! absent
    rw [live.inactive ctx absent i] at present
    contradiction
  obtain ⟨b,hb,rfl⟩ := belongs
  refine ⟨(live.allocated b hb).2.trans_le slots,?_⟩
  have index : i < (readOutput (live.paused b.start.key).machine).length := by
    by_contra! outside
    rw [live.projected b hb i,List.getElem?_eq_none outside] at present
    contradiction
  exact index.trans_le (rows b hb)

private theorem SchedulerLiveLedger.projected_rows {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (b : PieceBatch) (member : b ∈ batches) :
    let row := live.rows (live.slot b.start.key)
    let output := readOutput (live.paused b.start.key).machine
    (((List.range output.length).filter fun i => (row i).isSome).filterMap row) = contractPiece b.checkpoint output := by
  dsimp only
  rw [List.filterMap_filter]
  have each : live.rows (live.slot b.start.key) = fun i =>
      (readOutput (live.paused b.start.key).machine)[i]?.bind (contractedRow b.checkpoint) :=
    funext (live.projected b member)
  have keepPresent (i : ℕ) : (if (live.rows (live.slot b.start.key) i).isSome then
      live.rows (live.slot b.start.key) i else none) = live.rows (live.slot b.start.key) i := by
    cases live.rows (live.slot b.start.key) i <;> rfl
  simp only [keepPresent]
  rw [each]
  rw [← List.filterMap_filterMap,rowsAt_range _ _ le_rfl]
  rfl

private theorem SchedulerLiveLedger.nodes_length {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (b : PieceBatch) (member : b ∈ batches) :
    (live.nodes (live.slot b.start.key)).length =
      (contractPiece b.checkpoint (readOutput (live.paused b.start.key).machine)).length := by
  let slot := live.slot b.start.key
  let output := readOutput (live.paused b.start.key).machine
  let indices := (List.range output.length).filter fun i => (live.rows slot i).isSome
  let addr i := ledgerRowAddress (s.nr 2) (s.nr 56) slot (i+1) 0
  have allocated := live.allocated b member
  obtain ⟨unique,_,coincides,shape⟩ := live.ledger.ring slot allocated.1 allocated.2
  have fits : slot < 2^s.nr 2 := allocated.2.trans_le live.nextFits
  have injective : Function.Injective addr := by
    intro i j equal
    have three := ledgerInvariantImported_ledgerRowAddress_injective fits fits (by decide) (by decide) equal
    omega
  have present (i : ℕ) : i ∈ indices ↔ (live.rows slot i).isSome = true := by
    simp only [indices,List.mem_filter,List.mem_range]
    refine ⟨And.right,fun seen => ⟨?_,seen⟩⟩
    by_contra! outside
    rw [live.projected b member i,List.getElem?_eq_none outside] at seen
    contradiction
  have addressOrder : (live.nodes slot).Perm (indices.map addr) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mp unique).2 ((List.nodup_range.filter _).map injective)).mpr
    intro a
    constructor
    · intro included
      obtain ⟨i,rfl⟩ := shape a included
      exact List.mem_map.mpr ⟨i,(present i).mpr ((coincides i).mp included),rfl⟩
    · intro included
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp included
      exact (coincides i).mpr ((present i).mp mem)
  have rowCount : (indices.filterMap (live.rows slot)).length = indices.length := by
    apply List.filterMap_length_eq_length.mpr
    exact fun i hi => (present i).mp hi
  rw [← live.projected_rows b member,rowCount]
  simpa only [List.length_map] using addressOrder.length_eq

private theorem SchedulerLiveLedger.visible {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) :
    (readOutput s).Perm
      (batches.flatMap fun b => contractPiece b.checkpoint (readOutput (live.paused b.start.key).machine)) := by
  let ctx (b : PieceBatch) := live.slot b.start.key
  let output (b : PieceBatch) := readOutput (live.paused b.start.key).machine
  let listed (b : PieceBatch) :=
    ((List.range (output b).length).filter fun i => (live.rows (ctx b) i).isSome).map (ctx b,·)
  let keys := batches.flatMap listed
  have indexed (b : PieceBatch) (k : ℕ × ℕ) :
      k ∈ listed b ↔ k.1 = ctx b ∧ k.2 < (output b).length ∧ (live.rows k.1 k.2).isSome = true := by
    rcases k with ⟨c,i⟩
    change ((c,i) ∈ listed b) ↔ c = ctx b ∧ i < (output b).length ∧ (live.rows c i).isSome = true
    simp only [listed,List.mem_map,List.mem_filter,List.mem_range,Prod.mk.injEq]
    constructor
    · rintro ⟨j,present,rfl,rfl⟩
      exact ⟨rfl,present⟩
    · rintro ⟨rfl,present⟩
      exact ⟨i,present,rfl,rfl⟩
  have uniqueList (b : PieceBatch) : (listed b).Nodup := by
    apply List.Nodup.map
    · intro i j eq
      exact congrArg Prod.snd eq
    · exact List.nodup_range.filter _
  have allUnique (bs : List PieceBatch) (disjoint : (bs.map ctx).Nodup) :
      (bs.flatMap listed).Nodup := by
    induction bs with
    | nil => simp
    | cons b rest ih =>
      obtain ⟨notSeen,restDisjoint⟩ := List.nodup_cons.mp disjoint
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨uniqueList b,ih restDisjoint,?_⟩
      rintro k one k' other rfl
      obtain ⟨v,hv,seen⟩ := List.mem_flatMap.mp other
      have same := ((indexed b k).mp one).1.symm.trans ((indexed v k).mp seen).1
      exact notSeen (List.mem_map.mpr ⟨v,hv,same.symm⟩)
  have covered (k : ℕ × ℕ) : k ∈ keys ↔ k.1 < 2^s.nr 2 ∧ (live.rows k.1 k.2).isSome = true := by
    constructor
    · intro h
      obtain ⟨b,hb,listedK⟩ := List.mem_flatMap.mp h
      obtain ⟨eq,_,present⟩ := (indexed b k).mp listedK
      exact ⟨eq.symm ▸ (live.allocated b hb).2.trans_le live.nextFits,present⟩
    · rintro ⟨_,present⟩
      have belongs : ∃ b ∈ batches, ctx b = k.1 := by
        by_contra no
        have empty := live.inactive k.1 (fun b hb same => no ⟨b,hb,same⟩) k.2
        simp [empty] at present
      obtain ⟨b,hb,equal⟩ := belongs
      have small : k.2 < (output b).length := by
        by_contra outside
        rw [← equal,live.projected b hb,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at present
        simp at present
      exact List.mem_flatMap.mpr ⟨b,hb,(indexed b k).mpr ⟨equal.symm,small,present⟩⟩
  have layout (b : PieceBatch) (hb : b ∈ batches) :
      (listed b).filterMap (fun k => live.rows k.1 k.2) = contractPiece b.checkpoint (output b) := by
    simp only [listed,List.filterMap_map,Function.comp_def]
    exact live.projected_rows b hb
  have combine (bs : List PieceBatch) (inside : ∀ b ∈ bs, b ∈ batches) :
      (bs.flatMap listed).filterMap (fun k => live.rows k.1 k.2) =
        bs.flatMap (fun b => contractPiece b.checkpoint (output b)) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons,List.filterMap_append]
      rw [layout b (inside b (by simp)),ih (fun v hv => inside v (by simp [hv]))]
  have result := live.ledger.perm_of_enumeration keys (allUnique batches live.slots) covered
  simpa only [keys,combine batches (fun _ h => h)] using result

private theorem SchedulerLiveLedger.empty_of_bank (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (count : s.nm 0 = 0)
    (bank : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.nm (s.nr 56) (s.nr 2) 0 i = 0)
    (next : s.nr 59 = 2) (fits : 2 ≤ 2^s.nr 2) :
    Nonempty (SchedulerLiveLedger regs [] s) := by
  have zeroRow (slot index : ℕ) : s.nm (ledgerRowAddress (s.nr 2) (s.nr 56) slot index 0) = 0 := by
    let logical := 32*contextAddress (s.nr 2) slot index+1
    have h := bank logical (by intro i eq; dsimp [logical] at eq; omega)
    simpa only [logical,ledgerRowAddress,contextBankView,Nat.mul_zero,Nat.add_zero,Nat.add_assoc] using h
  refine ⟨{
    slot := fun _ => 0
    paused := fun _ => ({G := []} : InteractionState)
    buffers := fun _ => s
    rows := fun _ _ => none
    nodes := fun _ => []
    directory := fun key => bank (2*(2*key)) (by intro j same; omega)
    keys := by simp
    slots := by simp
    absent := fun _ _ => rfl
    allocated := by simp
    nextFits := next.trans_le fits
    children := by simp
    metadata := by simp
    bufferBanks := by simp
    graph := by simp
    projected := by simp
    inactive := fun _ _ _ => rfl
    ledger := ?_ }⟩
  refine ⟨liveLedgerImported_LedgerPositions_empty _ _ _ count ?_,?_,?_,?_⟩
  · rintro addr ⟨slot,index,_,rfl⟩
    exact zeroRow slot index
  · intro slot index _
    exact zeroRow slot (index+1)
  · intro position inside
    rw [count] at inside
    omega
  · intro slot low inside
    rw [next] at inside
    omega

private theorem SchedulerLiveLedger.empty (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (empty : SchedulerEmptyLedger s) (next : s.nr 59 = 2) (fits : 2 ≤ 2^s.nr 2) :
    Nonempty (SchedulerLiveLedger regs [] s) :=
  SchedulerLiveLedger.empty_of_bank regs s empty.count empty.bank next fits

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {s t : ArithmeticState} {height : ℕ}
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    PackedLedgerFrame s t height) ∧
  (∀ {s t u : ArithmeticState} {old new : ℕ}
    (first : PackedLedgerFrame s t old) (next : PackedLedgerFrame t u new)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56),
    PackedLedgerFrame s u (max old new)) ∧
  (∀ {s t : ArithmeticState} {old new : ℕ}
    (frame : PackedLedgerFrame s t old) (h : old ≤ new),
    PackedLedgerFrame s t new) ∧
  (∀ {s t : ArithmeticState} {position : ℕ}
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
    PackedLedgerFrame s t (s.nm 0)) ∧
  (∀ {s t : ArithmeticState}
    (room : 3*(s.nm 0+1) < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (head : LedgerNode (s.nr 2) (s.nr 56) (s.nr 45))
    (neighbor : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)))
    (physical : let p := s.nr 44
      let h := s.nr 45
      let d := s.nr 41
      let neighbor := s.nm (h+d)
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let indexed := Function.update (Function.update s.nm p (s.nm 0+1)) (owner (s.nm 0+1)) p
      let linked := Function.update (Function.update (Function.update (Function.update
        indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
      ∀ a, 3*(s.nm 0+1) < a → t.nm a = linked a ∧ t.rm a = s.rm a),
    PackedLedgerFrame s t (s.nm 0+1)) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59),
    SchedulerLedgerContents t row nodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (visible : readOutput t = readOutput s)
    (bank : ∀ i, (i % 8 = 1 ∨ i % 8 = 3) →
      contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i),
    SchedulerLedgerContents t row nodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes) (frame : ChildRunFrame s t)
    (active : 0 < s.nr 1) (room : 3*s.nm 0 < s.nr 56),
    SchedulerLedgerContents t row nodes) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (position slot index : ℕ) (inside : position < s.nm 0) (fits : slot < 2^s.nr 2)
    (owner : s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (position+1)) =
      ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0),
    (readOutput s)[position]? = row slot index) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (keys : List (ℕ × ℕ)) (unique : keys.Nodup)
    (covers : ∀ k : ℕ × ℕ, k ∈ keys ↔ k.1 < 2^s.nr 2 ∧ (row k.1 k.2).isSome = true),
    (readOutput s).Perm (keys.filterMap fun k => row k.1 k.2)) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slots height : ℕ) (bounded : ∀ slot i, (row slot i).isSome = true → slot < slots ∧ i < height),
    s.nm 0 ≤ slots*height) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (fits : slot < 2^s.nr 2)
    (present : (row slot index).isSome = true)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (room : 3*s.nm 0 < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2),
    ∃ position, SchedulerEraseRow s position) ∧
  (∀ {s : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (fits : slot < 2^s.nr 2)
    (vacant : row slot index = none)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (headAt : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0)
    (stride : s.nr 41 = 8*2^s.nr 2),
    LedgerNode (s.nr 2) (s.nr 56) (s.nr 44) ∧ LedgerNode (s.nr 2) (s.nr 56) (s.nr 45) ∧
      LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)) ∧ s.nm (s.nr 44) = 0) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (ledgerSlots rowCap : ℕ) (slots : s.nr 59 ≤ ledgerSlots)
    (rows : ∀ b ∈ batches, (readOutput (live.paused b.start.key).machine).length ≤ rowCap),
    ∀ ctx i, (live.rows ctx i).isSome = true → ctx < ledgerSlots ∧ i < rowCap) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (b : PieceBatch) (member : b ∈ batches),
    (live.nodes (live.slot b.start.key)).length =
      (contractPiece b.checkpoint (readOutput (live.paused b.start.key).machine)).length) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s),
    (readOutput s).Perm
      (batches.flatMap fun b => contractPiece b.checkpoint (readOutput (live.paused b.start.key).machine))) ∧
  (∀ (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (count : s.nm 0 = 0)
    (bank : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.nm (s.nr 56) (s.nr 2) 0 i = 0)
    (next : s.nr 59 = 2) (fits : 2 ≤ 2^s.nr 2),
    Nonempty (SchedulerLiveLedger regs [] s)) ∧
  (∀ (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (empty : SchedulerEmptyLedger s) (next : s.nr 59 = 2) (fits : 2 ≤ 2^s.nr 2),
    Nonempty (SchedulerLiveLedger regs [] s)) :=
  ⟨@PackedLedgerFrame.unchanged,
    @PackedLedgerFrame.trans,
    @PackedLedgerFrame.weaken,
    @PackedLedgerFrame.erase,
    @PackedLedgerFrame.append,
    @SchedulerLedgerContents.unchanged,
    @SchedulerLedgerContents.preserve_coordinator,
    @SchedulerLedgerContents.after_child,
    @SchedulerLedgerContents.owner_row,
    @SchedulerLedgerContents.perm_of_enumeration,
    @SchedulerLedgerContents.count_le,
    @SchedulerLedgerContents.erase_ready,
    @SchedulerLedgerContents.append_ready,
    @SchedulerLiveLedger.rows_bound,
    @SchedulerLiveLedger.nodes_length,
    @SchedulerLiveLedger.visible,
    @SchedulerLiveLedger.empty_of_bank,
    @SchedulerLiveLedger.empty⟩

#print axioms solution
