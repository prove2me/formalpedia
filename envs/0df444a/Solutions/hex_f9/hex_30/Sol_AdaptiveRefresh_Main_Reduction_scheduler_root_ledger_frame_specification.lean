-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_root_ledger_frame_specification
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T11:49:20.107629+00:00
-- url     : https://prove2.me/submissions/3489c801-8e69-4437-bffe-2245d3667254

import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_54.hex_05.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_table_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_20.hex_a8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_output_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem rootFrameImported_preserveCoordinator : (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (visible : readOutput t = readOutput s)
    (bank : ∀ i, (i % 8 = 1 ∨ i % 8 = 3) →
      contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i),
    SchedulerLedgerContents t row nodes) :=
  scheduler_ledger_invariant_specifications.2.2.2.2.2.2.1

private theorem rootFrameImported_preserveBank : (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (base : t.nr 56 = s.nr 56) (bits : t.nr 2 = s.nr 2)
    (nat : contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (real : contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx),
    StoredChild regs (atContext t ctx) q) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private noncomputable def rebaseRootLedger {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (metaReg : t.nr 57 = s.nr 57) (next : t.nr 59 = s.nr 59)
    (visible : readOutput t = readOutput s)
    (coordinator : ∀ i, (∀ k, i ≠ 8*k+5) →
      contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i)
    (images : ∀ ctx < 2^s.nr 2, 2 ≤ ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i)
    (metadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext s (live.slot b.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot b.start.key))+j.val)) :
    SchedulerLiveLedger regs batches t where
  slot := live.slot
  paused := live.paused
  buffers := fun k => {live.buffers k with nm := t.nm,rm := t.rm,nr := Function.update (live.buffers k).nr 56 (t.nr 56)}
  rows := live.rows
  nodes := live.nodes
  directory := fun key => by
    have bank := coordinator (2*(2*key)) (by intro j conflict; omega)
    rw [show pieceContextAddress t key = pieceContextAddress s key by simp [pieceContextAddress,pieceDirectoryAddress,bits,floor]]
    have same : t.nm (pieceContextAddress s key) = s.nm (pieceContextAddress s key) := by
      exact bank
    exact same.trans (live.directory key)
  keys := live.keys
  slots := live.slots
  absent := live.absent
  allocated := fun b hb => by simpa [next] using live.allocated b hb
  nextFits := by rw [bits,next]; exact live.nextFits
  children := fun b hb => by
    have allocated := live.allocated b hb
    have preserve := images (live.slot b.start.key) (allocated.2.trans_le live.nextFits) allocated.1
    exact rootFrameImported_preserveBank (live.children b hb) floor bits (funext fun i => (preserve i).1) (funext fun i => (preserve i).2)
  metadata := fun b hb j => by
    have keep := (metadata b hb j).trans (live.metadata b hb j)
    have distinct : childMetadataRegisters[j.val]'j.isLt ≠ 56 := by fin_cases j <;> decide
    simpa [metadataHead,atContext,metaReg,Function.update_of_ne distinct] using keep
  bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
  graph := live.graph
  projected := live.projected
  inactive := live.inactive
  ledger := rootFrameImported_preserveCoordinator live.ledger bits floor next visible (fun i tag => coordinator i (by intro k eq; omega))

private theorem rootFrameImported_sameBanks : (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState}
    (stored : StoredChild regs s q)
    (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    StoredChild regs t q) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem rootFrameImported_ledgerUnchanged : (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59),
    SchedulerLedgerContents t row nodes) :=
  scheduler_ledger_invariant_specifications.2.2.2.2.2.1

private theorem rootFrameImported_storeMark : (∀ (s : ArithmeticState) (key value index : ℕ),
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value (pieceContextAddress s index) =
      s.nm (pieceContextAddress s index)) :=
  scheduler_frame_table_specifications.2.2.2.1

private theorem rootFrameImported_addrIO : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

private theorem rootFrameImported_readOutput : (∀ {s t : ArithmeticState} (nat : ∀ i ≤ 3*s.nm 0, t.nm i = s.nm i)
    (real : t.rm = s.rm),
    readOutput t = readOutput s) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.1

private theorem rootFrameImported_addressInj : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

private noncomputable def markRootLedger {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (key value : ℕ)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (metadataBase : t.nr 57 = s.nr 57) (room : 3*s.nm 0 < s.nr 56)
    (metadataRoom : ∀ b ∈ batches, metadataHead (atContext s (live.slot b.start.key))+9 ≤ s.nr 56) :
    SchedulerLiveLedger regs batches t := by
  let address := frameRemovalAddress (s.nr 2) (s.nr 56) key
  have above : s.nr 56 ≤ address := by
    unfold address frameRemovalAddress
    exact rootFrameImported_addrIO (by omega)
  have sameOutput : readOutput t = readOutput s := by
    apply rootFrameImported_readOutput _ real
    intro i hi
    rw [nat,Function.update_of_ne (by omega : i ≠ address)]
  have bookkeeping := rootFrameImported_preserveCoordinator live.ledger bits floor next sameOutput (by
    intro i indexed
    rw [contextBankView,contextBankView,nat,Function.update_of_ne]
    intro eq
    have h := (rootFrameImported_addressInj (show 0 < 2^s.nr 2 by positivity) (show 0 < 2^s.nr 2 by positivity) eq).2
    change s.nr 56+i = s.nr 56+8*key+7 at h
    omega)
  refine {
    slot := live.slot
    paused := live.paused
    buffers := fun k => {live.buffers k with
      nm := t.nm
      rm := t.rm
      nr := Function.update (live.buffers k).nr 56 (t.nr 56)}
    rows := live.rows
    nodes := live.nodes
    directory := ?_
    keys := live.keys
    slots := live.slots
    absent := live.absent
    allocated := fun b hb => by simpa [next] using live.allocated b hb
    nextFits := by rw [bits,next]; exact live.nextFits
    children := ?_
    metadata := ?_
    bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
    graph := live.graph
    projected := live.projected
    inactive := live.inactive
    ledger := bookkeeping }
  · intro k
    have addr : pieceContextAddress t k = pieceContextAddress s k := by
      simp [pieceContextAddress,pieceDirectoryAddress,bits,floor]
    rw [addr,nat]
    exact (rootFrameImported_storeMark s key value k).trans (live.directory k)
  · intro b hb
    let ctx := live.slot b.start.key
    have fits : ctx < 2^s.nr 2 := (live.allocated b hb).2.trans_le live.nextFits
    have positive : 0 < ctx := by have := (live.allocated b hb).1; omega
    apply rootFrameImported_preserveBank (live.children b hb) floor bits _ (by rw [real])
    funext i
    rw [contextBankView,contextBankView,nat,Function.update_of_ne]
    intro hit
    exact (Nat.ne_of_gt positive) (rootFrameImported_addressInj fits (by positivity) hit).1
  · intro b hb j
    have atSame : metadataHead (atContext t (live.slot b.start.key)) =
        metadataHead (atContext s (live.slot b.start.key)) := by
      simp [metadataHead,atContext,metadataBase]
    rw [atSame,nat,Function.update_of_ne]
    · simpa [Function.update_of_ne (show childMetadataRegisters[j.val]'j.isLt ≠ 56 by fin_cases j <;> decide)]
        using live.metadata b hb j
    · have below := metadataRoom b hb
      have small := j.isLt
      omega

private noncomputable def keepRootLedger {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (metaReg : t.nr 57 = s.nr 57) (next : t.nr 59 = s.nr 59) :
    SchedulerLiveLedger regs batches t where
  slot := live.slot
  paused := live.paused
  buffers := live.buffers
  rows := live.rows
  nodes := live.nodes
  directory := fun key => by simpa [nat,pieceContextAddress,pieceDirectoryAddress,bits,floor] using live.directory key
  keys := live.keys
  slots := live.slots
  absent := live.absent
  allocated := fun b hb => by simpa [next] using live.allocated b hb
  nextFits := by simpa [next,bits] using live.nextFits
  children := fun b hb => rootFrameImported_sameBanks (live.children b hb) rfl bits floor nat real
  metadata := fun b hb j => by simpa [metadataHead,atContext,metaReg,nat] using live.metadata b hb j
  bufferBanks := fun b hb => by simpa [nat,real,floor] using live.bufferBanks b hb
  graph := live.graph
  projected := live.projected
  inactive := live.inactive
  ledger := rootFrameImported_ledgerUnchanged live.ledger nat real bits floor next

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (metaReg : t.nr 57 = s.nr 57) (next : t.nr 59 = s.nr 59)
    (visible : readOutput t = readOutput s)
    (coordinator : ∀ i, (∀ k, i ≠ 8*k+5) →
      contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i)
    (images : ∀ ctx < 2^s.nr 2, 2 ≤ ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i)
    (metadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext s (live.slot b.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot b.start.key))+j.val)),
    ∃ restored : SchedulerLiveLedger regs batches t,
      restored.slot = live.slot ∧ restored.paused = live.paused ∧
      restored.rows = live.rows ∧ restored.nodes = live.nodes ∧
      restored.buffers = fun k =>
        { live.buffers k with
          nm := t.nm
          rm := t.rm
          nr := Function.update (live.buffers k).nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (key value : ℕ)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (metadataBase : t.nr 57 = s.nr 57) (room : 3*s.nm 0 < s.nr 56)
    (metadataRoom : ∀ b ∈ batches, metadataHead (atContext s (live.slot b.start.key))+9 ≤ s.nr 56),
    ∃ restored : SchedulerLiveLedger regs batches t,
      restored.slot = live.slot ∧ restored.paused = live.paused ∧
      restored.rows = live.rows ∧ restored.nodes = live.nodes ∧
      restored.buffers =fun k =>
        { live.buffers k with
          nm := t.nm
          rm := t.rm
          nr := Function.update (live.buffers k).nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (metaReg : t.nr 57 = s.nr 57) (next : t.nr 59 = s.nr 59),
    ∃ restored : SchedulerLiveLedger regs batches t,
      restored.slot = live.slot ∧ restored.paused = live.paused ∧
      restored.rows = live.rows ∧ restored.nodes = live.nodes ∧
      restored.buffers =live.buffers) := by
  refine ⟨?_, ?_, ?_⟩
  · intro regs batches s t live bits floor metaReg next visible coordinator images metadata
    exact ⟨rebaseRootLedger live bits floor metaReg next visible coordinator images metadata,
      rfl, rfl, rfl, rfl, rfl⟩
  · intro regs batches s t live key value nat real bits floor next metadataBase room metadataRoom
    exact ⟨markRootLedger live key value nat real bits floor next metadataBase room metadataRoom,
      rfl, rfl, rfl, rfl, rfl⟩
  · intro regs batches s t live nat real bits floor metaReg next
    exact ⟨keepRootLedger live nat real bits floor metaReg next, rfl, rfl, rfl, rfl, rfl⟩

#print axioms solution
