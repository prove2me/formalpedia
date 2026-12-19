-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_child_commit_specifications_part
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T16:18:57.878692+00:00
-- url     : https://prove2.me/submissions/bbd598fd-a975-40a1-aab9-996b6fb94846

import Definitions.hex_a7.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsBatch
import Theorems.hex_15.hex_96.Thm_AdaptiveRefresh_Main_Reduction_scheduler_reconcile_logged_row_step
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_7e.hex_ec.Thm_AdaptiveRefresh_Main_Reduction_scheduler_program_entry_specifications
import Theorems.hex_6c.hex_ac.Thm_AdaptiveRefresh_Main_Reduction_scheduler_indexed_reconciliation_specifications
import Theorems.hex_e2.hex_cc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_reconciliation_scan_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_20.hex_a8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_output_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
import Theorems.hex_74.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_store_log_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private readIndexedRow from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private ledgerInsertRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private encodeLoggedStore from Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts

set_option linter.defProp false in
private abbrev scheduler_initial_replay_entry_specifications := @scheduler_dense_boundaries_specifications.1

set_option linter.defProp false in
private abbrev schedulerRun_window_past_entry := @scheduler_initial_replay_entry_specifications.2.2.1

set_option linter.defProp false in
private abbrev scheduler_installed_control_specifications := @scheduler_installed_runs_specifications.1

set_option linter.defProp false in
private abbrev scheduler_native_activation_specifications := @scheduler_installed_runs_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinCallback_strength := @scheduler_installed_control_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinNative_strength := @scheduler_installed_control_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerCounter_of_no_draw := @scheduler_native_activation_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_routed_activation := @scheduler_native_activation_specifications.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.no_draw := @scheduler_quiet_control_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinGuardedBlock_quiet := @scheduler_quiet_control_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_ledger_row_append_specifications := @scheduler_replay_frame_batch_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_ledger_row_erase_specifications := @scheduler_replay_frame_batch_specifications.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.append_physical := @scheduler_ledger_row_append_specifications.2

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.erase_physical := @scheduler_ledger_row_erase_specifications.2

set_option linter.defProp false in
private abbrev LedgerNode.mountedEdit_above := @scheduler_ledger_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev LedgerNode.mountedEdit_ne_link := @scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev LedgerNode.mountedEdit_owner_ne_link := @scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.append := @scheduler_ledger_invariant_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.erase := @scheduler_ledger_invariant_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.trans := @scheduler_ledger_invariant_specifications.2.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.unchanged := @scheduler_ledger_invariant_specifications.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.weaken := @scheduler_ledger_invariant_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.after_child := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.append_ready := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.count_le := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.erase_ready := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.preserve_coordinator := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.unchanged := @scheduler_ledger_invariant_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev appendLedgerOutput_controls := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev appendLedgerOutput_positions := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev appendLedgerOutput_readOutput := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev appendLedgerOutput_relocate := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.1

set_option linter.defProp false in
private abbrev eraseLedgerOutput_controls := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev eraseLedgerOutput_positions := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev eraseLedgerOutput_relocate := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_afterErase := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_afterProject := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_length := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_lookup := @scheduler_indexed_reconciliation_specifications.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_project := @scheduler_indexed_reconciliation_specifications.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_select := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev replay_projected_rows_filtered := @scheduler_indexed_reconciliation_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReconcileCode_length := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerReconcile_begin := @scheduler_reconciliation_scan_specifications.2.1

set_option linter.defProp false in
private abbrev schedulerReconcile_continue := @scheduler_reconciliation_scan_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReconcile_finish := @scheduler_reconciliation_scan_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReconcile_scanHeight := @scheduler_reconciliation_scan_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReconcile_scanLog := @scheduler_reconciliation_scan_specifications.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerReconcile_setup := @scheduler_reconciliation_scan_specifications.1

set_option linter.defProp false in
private abbrev StoredChild.preserve_bank := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.readOutput := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerParkCode_length := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerPark_correct := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ChildLogSegment.preserve := @scheduler_store_log_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ChildStoreTrace.retarget := @scheduler_store_log_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ledgerLogAddress_add := @scheduler_store_log_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev mountedEdit_relocateBranch_liveRun := @instruction_block_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerAbsoluteCore_run := @scheduler_online_block_specifications.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinGuardedBlock_transfer := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein_no_draw_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev onlineRun_same_outputs_graph := @scheduler_yield_guard_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev pausedYield_visible_frame := @scheduler_yield_guard_specifications.2.2.1

set_option linter.defProp false in
private abbrev deliver_empty_message := @scheduler_yield_guard_specifications.1

set_option linter.defProp false in
private abbrev schedulerCallback_targets_after_entry := @scheduler_program_entry_specifications.2.1

set_option linter.defProp false in
private abbrev arithmeticRun_preserves_register := @scheduler_birth_install_specifications.1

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

theorem schedulerBlock_instruction
    {P pre block post : OnlineProgram} (layout : P = pre++block++post)
    {test : ArithmeticInstruction → Prop}
    (scope : ∀ inst ∈ block, ∃ op : ArithmeticInstruction, inst = .core op ∧ test op)
    {pc : ℕ} (lower : pre.length ≤ pc) (upper : pc < pre.length+block.length) :
    ∃ op : ArithmeticInstruction, P[pc]? = some (.core op) ∧ test op := by
  have inside : pc-pre.length < block.length := by omega
  obtain ⟨op,instruction,unchanged⟩ := scope _ (List.getElem_mem (l := block) inside)
  refine ⟨op,?_,unchanged⟩
  rw [layout,List.append_assoc,List.getElem?_append_right lower,List.getElem?_append_left inside,
    List.getElem?_eq_getElem inside,instruction]

private theorem administrative_work {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}) :
    t = {s with machine := t.machine,work := s.work+(b+a)} := by
  calc
    t = {u with machine := t.machine,work := u.work+b} := second
    _ = _ := by rw [first]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem schedulerPark_online (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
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
  have parked := schedulerPark_correct pad [] regs s.machine childPC (pc.trans length.symm) live fits supported room
  dsimp only at parked ⊢
  rw [length,List.append_nil] at parked
  obtain ⟨target,alive,stored,metadata,keep,lo,hi,log,others,_⟩ := parked
  rw [schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running alive]
  exact ⟨rfl,target,alive,stored,metadata,keep,lo,hi,by simpa [ledgerLogAddress,Nat.add_assoc] using log,others⟩

set_option linter.defProp false in
private abbrev schedulerReconcile_stepRow := @scheduler_reconcile_logged_row_step

/-- State shared by both reconciliation loops. Only the selected
piece's row function can change. The frame is measured from entry
with a uniform bound on the public output arena. -/


private theorem ReconcilePieceState.unchanged {s t u : ArithmeticState} {childPC slots rowCap : ℕ}
    {baseRows : ℕ → ℕ → Option Edge} {rows : ℕ → Option Edge} {parents : List ℕ}
    (state : ReconcilePieceState s t childPC slots rowCap baseRows rows parents)
    (nat : u.nm = t.nm) (real : u.rm = t.rm)
    (keep : ∀ j, j ∈ ([1,2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] : List ℕ) → u.nr j = t.nr j) :
    ReconcilePieceState s u childPC slots rowCap baseRows rows parents := by
  obtain ⟨nodes,book⟩ := state.storage
  refine ⟨fun j h => (keep j h).trans (state.registers j h),state.bound,
    ⟨nodes,book.unchanged nat real (keep 2 (by decide)) (keep 56 (by decide)) (keep 59 (by decide))⟩,?_,?_,?_⟩
  · exact ⟨by rw [nat,real]; exact state.banks.arrays,by rw [nat,real]; exact state.banks.child,
      by rw [nat]; exact state.banks.log,by rw [nat,real]; exact state.banks.coordinator⟩
  · rw [← state.source]
    simp [readOutput,activeChildState,nat,real,keep 1 (by decide),keep 2 (by decide),keep 56 (by decide)]
  · simpa [nat,keep 19 (by decide)] using state.labels

private theorem ReconcilePieceState.step (pre post : List ArithmeticInstruction) (dispatch childPC slots rowCap : ℕ)
    (s t : ArithmeticState) (baseRows : ℕ → ℕ → Option Edge) (rows : ℕ → Option Edge) (parents : List ℕ)
    (state : ReconcilePieceState s t childPC slots rowCap baseRows rows parents)
    (pc : t.pc = pre.length+108) (live : t.halted = false)
    (slot : 2 ≤ s.nr 1 ∧ s.nr 1 < s.nr 59) (bits : s.nr 59 ≤ 2^s.nr 2) (slotsFit : s.nr 1 < slots)
    (uniform : ∀ ctx i, (baseRows ctx i).isSome = true → ctx < slots ∧ i < rowCap)
    (capacity : (readOutput (activeChildState s childPC)).length ≤ rowCap)
    (head : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0)
    (ledgerStride : s.nr 41 = 8*2^s.nr 2) (childStride : s.nr 61 = 2*2^s.nr 2)
    (height : s.nr 36 = (readOutput (activeChildState s childPC)).length)
    (arrayRoom : s.nr 19+4+parents.length ≤ s.nr 56)
    (separated : 3*(slots*rowCap+1) < s.nr 19+4) (space : 3*(slots*rowCap+1) < s.nr 56)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s childPC)).length),
      let e := (readOutput (activeChildState s childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length) :
    let target i := ((readOutput (activeChildState s childPC))[i]?).bind (projectLedgerEdge parents)
    ∃ ticks ≤ 28*s.nr 2+197,
      let u := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] t
      ReconcilePieceState s u childPC slots rowCap baseRows (Function.update rows (t.nr 34) (target (t.nr 34))) parents ∧
      u.pc = pre.length+(if t.nr 51 = 0 then 51 else 54) ∧ u.halted = false ∧ u.nr 8 = 0 ∧
      u.nr 52 = t.nr 52+(if t.nr 51 = 0 then 1 else 0) ∧
      (∀ j, j ∈ ([35,39,40,41,51] : List ℕ) → u.nr j = t.nr j) ∧
      (∀ i, u.nm (ledgerLogAddress (t.nr 2) (t.nr 56) i) = t.nm (ledgerLogAddress (t.nr 2) (t.nr 56) i)) := by
  let ctx := s.nr 1
  let allRows := Function.update baseRows ctx rows
  obtain ⟨nodes,book⟩ := state.storage
  have keep := state.registers
  have bound : t.nm 0 ≤ slots*rowCap := book.count_le slots rowCap (by
    intro key i present
    change (Function.update baseRows ctx rows key i).isSome = true at present
    by_cases presentCtx : key = ctx
    · subst key
      rw [Function.update_self] at present
      exact ⟨slotsFit,state.bound i present⟩
    · rw [Function.update_of_ne presentCtx] at present
      exact uniform key i present)
  have here (j : ℕ) (ok : j ∈ ([1,2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] : List ℕ)) :
      t.nr j = s.nr j := keep j ok
  have vert : ∀ i (hi : i < (readOutput (activeChildState t childPC)).length),
      let e := (readOutput (activeChildState t childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length := by simpa [state.source] using vertices
  have executed := schedulerReconcile_stepRow pre post dispatch childPC t allRows nodes parents pc live book
    (by rwa [here 1 (by decide),here 59 (by decide)]) (by rwa [here 59 (by decide),here 2 (by decide)])
    (by rwa [here 41 (by decide),here 2 (by decide)]) (by rwa [here 61 (by decide),here 2 (by decide)])
    (by rwa [here 45 (by decide),here 2 (by decide),here 56 (by decide),here 1 (by decide)])
    (by rwa [here 36 (by decide),state.source]) state.labels
    (by rwa [here 19 (by decide),here 56 (by decide)]) (by rw [here 19 (by decide)]; omega)
    (by rw [here 56 (by decide)]; omega) vert
  dsimp only at executed
  rw [here 2 (by decide)] at executed
  obtain ⟨ticks,cost,nextNodes,arrived,alive,zero,cursor,_,bookNext,frame,regs⟩ := executed
  let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
  let u := f^[ticks] t
  let out := readOutput (activeChildState s childPC)
  let newRows := Function.update rows (t.nr 34) (out[t.nr 34]?.bind (projectLedgerEdge parents))
  have newBound (i : ℕ) (present : (newRows i).isSome = true) : i < rowCap := by
    by_cases same : i = t.nr 34
    · subst i
      by_contra large
      have past : out.length ≤ t.nr 34 := by dsimp [out]; omega
      simp [newRows,List.getElem?_eq_none past] at present
    · exact state.bound i (by simpa [newRows,Function.update_of_ne same] using present)
  have corrected : SchedulerLedgerContents u (Function.update baseRows ctx newRows) nextNodes := by
    change SchedulerLedgerContents u _ nextNodes at bookNext
    simpa only [state.source,here 1 (by decide),allRows,ctx,newRows,out,Function.update_self,Function.update_idem] using bookNext
  have finalFrame : PackedLedgerFrame s u (slots*rowCap+1) :=
    (state.banks.trans frame (here 2 (by decide)) (here 56 (by decide))).weaken (by omega)
  have finalRegs (j : ℕ) (safe : j ∈ ([1,2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] : List ℕ)) :
      u.nr j = s.nr j := by
    have included : ([1,2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] : List ℕ).Sublist
        [1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,56,57,58,59,60,61] := by decide
    exact (regs j (included.subset safe)).trans (here j safe)
  have view : readOutput (activeChildState u childPC) = out := by
    have ctxFits : ctx < 2^s.nr 2 := slot.2.trans_le bits
    have pos : 0 < ctx := by dsimp [ctx]; omega
    have natView : contextBankView u.nm (s.nr 56) (s.nr 2) ctx =
        contextBankView s.nm (s.nr 56) (s.nr 2) ctx :=
      funext (fun i => (finalFrame.child ctx ctxFits pos i).1)
    have realView : contextBankView u.rm (s.nr 56) (s.nr 2) ctx =
        contextBankView s.rm (s.nr 56) (s.nr 2) ctx :=
      funext (fun i => (finalFrame.child ctx ctxFits pos i).2)
    simp [readOutput,activeChildState,out,finalRegs 56 (by decide),finalRegs 2 (by decide),
      finalRegs 1 (by decide),ctx,natView,realView]
  have labels : ChildArray u.nm (u.nr 19+4) parents.length parents := by
    rw [regs 19 (by decide)]
    refine ⟨state.labels.length_eq,fun i hi => ?_⟩
    have above : 3*(t.nm 0+1) < t.nr 19+4+i := by rw [here 19 (by decide)]; omega
    have below : t.nr 19+4+i < t.nr 56 := by rw [here 19 (by decide),here 56 (by decide)]; omega
    exact (frame.arrays _ above below).1.trans (state.labels.cells i hi)
  refine ⟨ticks,cost,⟨finalRegs,newBound,⟨nextNodes,corrected⟩,finalFrame,view,labels⟩,arrived,alive,zero,cursor,?_,frame.log⟩
  intro j safe
  have included : ([35,39,40,41,51] : List ℕ).Sublist
      [1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,56,57,58,59,60,61] := by decide
  exact regs j (included.subset safe)

private theorem ReconcileLogCursor.preserve {s t : ArithmeticState} {bits height stride : ℕ} {words : List ℕ}
    (log : ReconcileLogCursor bits height stride words s) (aligned : stride = 8*2^bits)
    (live : t.halted = false) (zero : t.nr 8 = 0)
    (keep : ∀ j, j ∈ ([2,35,39,40,41,56] : List ℕ) → t.nr j = s.nr j)
    (cells : ∀ i, t.nm (ledgerLogAddress bits (s.nr 56) i) = s.nm (ledgerLogAddress bits (s.nr 56) i)) :
    ReconcileLogCursor bits height stride words t := by
  obtain ⟨_,_,width,high,d,endAt,read,first,base⟩ := log
  refine ⟨live,zero,(keep 2 (by decide)).trans width,(keep 39 (by decide)).trans high,
    (keep 41 (by decide)).trans d,by simpa [keep 40 (by decide),keep 35 (by decide)] using endAt,?_,?_⟩
  · intro i
    rw [keep 35 (by decide),base,aligned,← ledgerLogAddress_add,cells,ledgerLogAddress_add,← aligned,← base]
    exact read i
  · exact ⟨first,by rw [keep 35 (by decide),keep 56 (by decide),base]⟩

/-- Complete both concrete loops from the initialized reconciliation
state and then return to the root dispatcher. -/
private theorem schedulerReconcile_worker (pre post : List ArithmeticInstruction) (dispatch childPC slots rowCap : ℕ)
    (s : ArithmeticState) (baseRows : ℕ → ℕ → Option Edge) (parents : List ℕ) (words : List ℕ)
    (nodes : ℕ → List ℕ) (book : SchedulerLedgerContents s baseRows nodes)
    (pc : s.pc = pre.length+51) (live : s.halted = false) (phase : s.nr 51 = 0) (zero : s.nr 8 = 0)
    (beginAt : s.nr 52 = min (s.nr 36) (s.nr 37)) (endAt : s.nr 39 = max (s.nr 36) (s.nr 37))
    (log : ReconcileLogCursor (s.nr 2) (s.nr 39) (s.nr 41) words s) (heightFits : s.nr 39 ≤ 2^s.nr 2)
    (slot : 2 ≤ s.nr 1 ∧ s.nr 1 < s.nr 59) (bits : s.nr 59 ≤ 2^s.nr 2) (slotsFit : s.nr 1 < slots)
    (uniform : ∀ ctx i, (baseRows ctx i).isSome = true → ctx < slots ∧ i < rowCap)
    (capacity : (readOutput (activeChildState s childPC)).length ≤ rowCap)
    (head : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0)
    (ledgerStride : s.nr 41 = 8*2^s.nr 2) (childStride : s.nr 61 = 2*2^s.nr 2)
    (height : s.nr 36 = (readOutput (activeChildState s childPC)).length)
    (labels : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (arrayRoom : s.nr 19+4+parents.length ≤ s.nr 56)
    (separated : 3*(slots*rowCap+1) < s.nr 19+4) (space : 3*(slots*rowCap+1) < s.nr 56)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s childPC)).length),
      let e := (readOutput (activeChildState s childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length) :
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let first := min (s.nr 36) (s.nr 37)
    let gap := max (s.nr 36) (s.nr 37)-first
    let rowCost := 28*s.nr 2+197
    let quotient := 1+(s.nr 2+4)*(11+4*(s.nr 2+4))
    let target i := ((readOutput (activeChildState s childPC))[i]?).bind (projectLedgerEdge parents)
    let rows := (List.range' first gap ++ words.filterMap (reconcileLogRow (s.nr 39))).foldl
      (fun table i => Function.update table i (target i)) (baseRows (s.nr 1))
    ∃ ticks ≤ gap*(3+rowCost)+words.length*(23+2*quotient+rowCost)+6, ∃ nodes,
      let t := f^[ticks] s
      t.pc = dispatch ∧ t.halted = false ∧ t.nr 1 = 1 ∧ t.nr 12 = s.nr 61 ∧
      SchedulerLedgerContents t (Function.update baseRows (s.nr 1) rows) nodes ∧
      PackedLedgerFrame s t (slots*rowCap+1) ∧
      (∀ j, j ∈ ([2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] : List ℕ) → t.nr j = s.nr j) := by
  let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
  let first := min (s.nr 36) (s.nr 37)
  let gap := max (s.nr 36) (s.nr 37)-first
  let rowCost := 28*s.nr 2+197
  let quotient := 1+(s.nr 2+4)*(11+4*(s.nr 2+4))
  let target (i : ℕ) := ((readOutput (activeChildState s childPC))[i]?).bind (projectLedgerEdge parents)
  let stable rows t := ReconcilePieceState s t childPC slots rowCap baseRows rows parents
  let stableHeight rows t := stable rows t ∧ ReconcileLogCursor (s.nr 2) (s.nr 39) (s.nr 41) words t
  have init : stable (baseRows (s.nr 1)) s := by
    refine ⟨fun _ _ => rfl,fun i hi => (uniform _ i hi).2,⟨nodes,?_⟩,
      PackedLedgerFrame.unchanged rfl rfl,rfl,labels⟩
    simpa only [Function.update_eq_self] using book
  have admin (rows : ℕ → Option Edge) (t u : ArithmeticState) (ok : stableHeight rows t)
      (nat : u.nm = t.nm) (real : u.rm = t.rm) (alive : u.halted = t.halted)
      (keep : ∀ j, j ≠ 34 → u.nr j = t.nr j) :
      stableHeight rows u := by
    refine ⟨ok.1.unchanged nat real (fun j safe => keep j (by rintro rfl; simp at safe)),?_⟩
    refine ReconcileLogCursor.preserve ok.2 ledgerStride ?_ ?_ (fun j safe => keep j (by rintro rfl; simp at safe))
      (fun _ => congrFun nat _)
    · exact alive.trans ok.2.1
    · exact (keep 8 (by decide)).trans ok.2.2.1
  have branch (rows : ℕ → Option Edge) (u : ArithmeticState) (rLive : u.halted = false)
      (rReady : stable rows u) (rPC : u.pc = pre.length+108) :=
    ReconcilePieceState.step pre post dispatch childPC slots rowCap s u baseRows rows parents rReady rPC rLive
      slot bits slotsFit uniform capacity head ledgerStride childStride height arrayRoom separated space vertices
  have interval := schedulerReconcile_scanHeight pre post dispatch (s.nr 39) stableHeight target rowCost admin
    (by
      intro rows i q ready alive qPC qIndex qHeight qCursor qPhase
      obtain ⟨ticks,cost,next,rejoined,stillLive,z,advanced,keep,cells⟩ := branch rows q alive ready.1 qPC
      let t := f^[ticks] q
      have nextWords : ReconcileLogCursor (s.nr 2) (s.nr 39) (s.nr 41) words t := by
        apply ReconcileLogCursor.preserve ready.2 ledgerStride stillLive z
        · intro j safe
          by_cases h : j = 2 ∨ j = 56
          · have membership : j ∈ ([1,2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] : List ℕ) := by
              simp only [List.mem_cons,List.mem_singleton]; tauto
            exact (next.registers j membership).trans (ready.1.registers j membership).symm
          · exact keep j (by simp only [List.mem_cons,List.mem_singleton] at safe h ⊢; tauto)
        · simpa [ready.1.registers 2 (by decide)] using cells
      exact ⟨ticks,cost,⟨by simpa [qIndex] using next,nextWords⟩,stillLive,by simpa [qPhase] using rejoined,
        (keep 39 (by decide)).trans qHeight,by simpa [qCursor,qPhase] using advanced,
        (keep 51 (by decide)).trans qPhase,z⟩)
    (baseRows (s.nr 1)) first gap s ⟨init,log⟩ live pc beginAt rfl
    (by
      change (min (s.nr 36) (s.nr 37))+(max (s.nr 36) (s.nr 37)-min (s.nr 36) (s.nr 37)) = s.nr 39
      rw [endAt,Nat.add_sub_of_le (Nat.le_trans (min_le_left _ _) (le_max_left _ _))]) phase zero
  obtain ⟨heightTicks,heightCost,ready,afterHeight,atLog,_,_,_⟩ := interval
  let q := f^[heightTicks] s
  let part := (List.range' first gap).foldl (fun table i => Function.update table i (target i)) (baseRows (s.nr 1))
  have scan := schedulerReconcile_scanLog pre post dispatch (s.nr 2) (s.nr 39) (s.nr 41) heightFits
    (by rw [ledgerStride]; positivity) ledgerStride stable target rowCost
    (by
      intro rows x y state nat real keep
      apply state.unchanged nat real
      intro j h
      apply keep
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
      omega)
    (by
      intro rows rest x index state reading address indexAt logged
      obtain ⟨ticks,cost,next,rejoined,alive,z,_,keep,cells⟩ := branch rows x reading.1 state address
      let t := f^[ticks] x
      refine ⟨ticks,cost,by simpa only [indexAt] using next,?_,by simp only [logged,one_ne_zero,if_false] at rejoined; exact rejoined⟩
      apply ReconcileLogCursor.preserve reading ledgerStride alive z
      · intro j safe
        by_cases h : j = 2 ∨ j = 56
        · have membership : j ∈ ([1,2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] : List ℕ) := by
            simp only [List.mem_cons,List.mem_singleton]; tauto
          exact (next.registers j membership).trans (state.registers j membership).symm
        · exact keep j (by simp only [List.mem_cons,List.mem_singleton] at safe h ⊢; tauto)
      · simpa [state.registers 2 (by decide)] using cells)
    part words q ready.1 ready.2 atLog
  obtain ⟨logTicks,logCost,lastState,logEmpty,logPC⟩ := scan
  let w := f^[logTicks] q
  have done : w.nr 40 ≤ w.nr 35 := by
    have bound : w.nr 40 = w.nr 35+([] : List ℕ).length*s.nr 41 := logEmpty.2.2.2.2.2.1
    simpa only [List.length_nil,zero_mul,Nat.add_zero] using le_of_eq bound
  have finish := schedulerReconcile_finish pre post dispatch w logPC logEmpty.1 done
  let t := f^[5] w
  obtain ⟨lastNodes,stored⟩ := lastState.storage
  have combined : f^[5+(logTicks+heightTicks)] s = t := by
    rw [Function.iterate_add_apply f 5,Function.iterate_add_apply f logTicks]
  have sumCost : 5+(logTicks+heightTicks) ≤ gap*(3+rowCost)+words.length*(23+2*quotient+rowCost)+6 := by
    have costHeight : heightTicks ≤ gap*(3+rowCost)+1 := heightCost
    have costLog : logTicks ≤ words.length*(23+2*quotient+rowCost) := logCost
    omega
  refine ⟨5+(logTicks+heightTicks),sumCost,lastNodes,?_⟩
  rw [combined,show t = _ from finish,List.foldl_append]
  have packed : PackedLedgerFrame s w (slots*rowCap+1) := lastState.banks
  refine ⟨rfl,logEmpty.1,by simp,?_,?_,⟨packed.arrays,packed.child,packed.log,packed.coordinator⟩,?_⟩
  · have strideAt : w.nr 61 = s.nr 61 := lastState.registers 61 (by decide)
    simp [strideAt]
  · exact stored.unchanged rfl rfl rfl rfl rfl
  · intro j safe
    have no : j ≠ 1 ∧ j ≠ 8 ∧ j ≠ 12 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      omega
    have included : ([2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] : List ℕ).Sublist
        [1,2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] := by decide
    have keep : w.nr j = s.nr j := lastState.registers j (included.subset safe)
    simpa only [Function.update_of_ne no.1,Function.update_of_ne no.2.1,Function.update_of_ne no.2.2] using keep


/-- The full reconciliation handler replaces exactly the selected
piece's projected output. It returns to the root with the same
private banks and work log after accounting for every fetched word. -/
private theorem schedulerReconcile_commits (pre post : List ArithmeticInstruction) (dispatch childPC slots rowCap : ℕ)
    (s old : ArithmeticState) (baseRows : ℕ → ℕ → Option Edge) (parents : List ℕ) (log : List (Bool × ℕ))
    (nodes : ℕ → List ℕ) (book : SchedulerLedgerContents s baseRows nodes)
    (pc : s.pc = pre.length) (live : s.halted = false)
    (past : baseRows (s.nr 1) = fun i => (readOutput old)[i]?.bind (projectLedgerEdge parents))
    (trace : ChildStoreTrace old log (activeChildState s childPC)) (oldHeight : s.nr 37 = old.nm 0)
    (first : ℕ) (logBase : s.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) first)
    (logEnd : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) (first+log.length))
    (logData : ∀ i : Fin log.length,
      s.nm (ledgerLogAddress (s.nr 2) (s.nr 56) (first+i.val)) = encodeLoggedStore log[i])
    (capBits : rowCap ≤ 2^s.nr 2) (oldCap : old.nm 0 ≤ rowCap)
    (slot : 2 ≤ s.nr 1 ∧ s.nr 1 < s.nr 59) (bits : s.nr 59 ≤ 2^s.nr 2) (slotsFit : s.nr 1 < slots)
    (uniform : ∀ ctx i, (baseRows ctx i).isSome = true → ctx < slots ∧ i < rowCap)
    (capacity : (readOutput (activeChildState s childPC)).length ≤ rowCap)
    (ledgerStride : s.nr 41 = 8*2^s.nr 2) (childStride : s.nr 61 = 2*2^s.nr 2)
    (labels : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (arrayRoom : s.nr 19+4+parents.length ≤ s.nr 56)
    (separated : 3*(slots*rowCap+1) < s.nr 19+4) (space : 3*(slots*rowCap+1) < s.nr 56)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s childPC)).length),
      let e := (readOutput (activeChildState s childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length) :
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let oldHeight := old.nm 0
    let newHeight := (activeChildState s childPC).nm 0
    let gap := max oldHeight newHeight-min oldHeight newHeight
    let rowCost := 28*s.nr 2+197
    let quotient := 1+(s.nr 2+4)*(11+4*(s.nr 2+4))
    let rows i := ((readOutput (activeChildState s childPC))[i]?).bind (projectLedgerEdge parents)
    ∃ ticks ≤ 12*s.nr 2+46+gap*(3+rowCost)+log.length*(23+2*quotient+rowCost), ∃ nodes,
      let t := f^[ticks] s
      t.pc = dispatch ∧ t.halted = false ∧ t.nr 1 = 1 ∧ t.nr 12 = s.nr 61 ∧
      SchedulerLedgerContents t (Function.update baseRows (s.nr 1) rows) nodes ∧
      PackedLedgerFrame s t (slots*rowCap+1) ∧
      (∀ j, j ∈ ([2,19,27,28,38,40,41,56,57,58,59,60,61] : List ℕ) → t.nr j = s.nr j) := by
  let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
  let a := 12*s.nr 2+33
  let q := f^[a] s
  obtain ⟨qPC,qLive,qHeight,qHead,qNat,qReal,_,qKeep⟩ := schedulerReconcile_setup pre post dispatch childPC s pc live
  let b := if q.nr 36 ≤ q.nr 37 then 7 else 6
  let u := f^[b] q
  let nextHeight := (activeChildState s childPC).nm 0
  let words := log.map encodeLoggedStore
  have prepared := schedulerReconcile_begin pre post dispatch q qPC qLive
  have uState : u = {q with
      pc := pre.length+51
      nr := Function.update (Function.update (Function.update (Function.update (Function.update
        q.nr 8 0) 51 0) 35 (q.nr 38)) 52 (min (q.nr 36) (q.nr 37))) 39 (max (q.nr 36) (q.nr 37))} := prepared
  have registered (j : ℕ) (allowed : j = 1 ∨ j = 2 ∨ 8 < j)
      (clear : j ∉ ([35,36,39,45,51,52] : List ℕ)) : u.nr j = s.nr j := by
    have h : j ≠ 8 := by omega
    simp only [List.mem_cons,List.mem_singleton,not_or] at clear
    rw [uState]
    simp only [Function.update_of_ne h,Function.update_of_ne (by tauto : j ≠ 35),
      Function.update_of_ne (by tauto : j ≠ 39),Function.update_of_ne (by tauto : j ≠ 51),
      Function.update_of_ne (by tauto : j ≠ 52)]
    exact qKeep j allowed (by tauto) (by tauto)
  have uBits := registered 2 (by decide) (by decide)
  have uFloor := registered 56 (by decide) (by decide)
  have uSlot := registered 1 (by decide) (by decide)
  have uStride := registered 41 (by decide) (by decide)
  have uNat : u.nm = s.nm := by rw [uState]; exact qNat
  have uReal : u.rm = s.rm := by rw [uState]; exact qReal
  have uLive : u.halted = false := by rw [uState]; exact qLive
  have retained : readOutput (activeChildState u childPC) = readOutput (activeChildState s childPC) := by
    simp [readOutput,activeChildState,uBits,uFloor,uSlot,uNat,uReal]
  have qHeightAt : q.nr 36 = nextHeight := by
    change q.nr 36 = (readOutput (activeChildState s childPC)).length at qHeight
    simpa only [readOutput,List.length_map,List.length_range,nextHeight] using qHeight
  have qOldHeight : q.nr 37 = old.nm 0 := (qKeep 37 (by decide) (by decide) (by decide)).trans oldHeight
  have uHeight : u.nr 36 = nextHeight := by
    rw [uState]
    exact qHeightAt
  have uOldHeight : u.nr 37 = old.nm 0 := (registered 37 (by decide) (by decide)).trans oldHeight
  have uHigh : u.nr 39 = max nextHeight (old.nm 0) := by
    rw [uState]
    change max (q.nr 36) (q.nr 37) = _
    rw [qHeightAt,qOldHeight]
  have uStart : u.nr 52 = min (u.nr 36) (u.nr 37) := by rw [uState]; simp
  have uEnd : u.nr 39 = max (u.nr 36) (u.nr 37) := by rw [uState]; simp
  have uBase : u.nr 35 = ledgerLogAddress (s.nr 2) (s.nr 56) first := by
    rw [uState]
    simpa only [Function.update_of_ne (by decide : (35 : ℕ) ≠ 39),Function.update_of_ne (by decide : (35 : ℕ) ≠ 52),
      Function.update_self] using (qKeep 38 (by decide) (by decide) (by decide)).trans logBase
  have uZero : u.nr 8 = 0 := by rw [uState]; simp
  have uLog : ReconcileLogCursor (u.nr 2) (u.nr 39) (u.nr 41) words u := by
    refine ⟨uLive,uZero,rfl,rfl,rfl,?_,?_,⟨first,by rw [uBits,uFloor,uBase]⟩⟩
    · rw [uBase,uStride,ledgerStride,registered 40 (by decide) (by decide),logEnd,ledgerLogAddress_add]
      simp [words]
    · intro i
      let j : Fin log.length := ⟨i.val,by simpa [words] using i.isLt⟩
      rw [uBase,uStride,ledgerStride,← ledgerLogAddress_add,uNat]
      simpa [words,j] using logData j
  have uBook := book.unchanged uNat uReal uBits uFloor (registered 59 (by decide) (by decide))
  have uLabels : ChildArray u.nm (u.nr 19+4) parents.length parents := by
    simpa [uNat,registered 19 (by decide) (by decide)] using labels
  have uCap : (readOutput (activeChildState u childPC)).length ≤ rowCap := by rwa [retained]
  have uVerts : ∀ i (hi : i < (readOutput (activeChildState u childPC)).length),
      let e := (readOutput (activeChildState u childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length := by simpa [retained] using vertices
  have uHead : u.nr 45 = ledgerRowAddress (u.nr 2) (u.nr 56) (u.nr 1) 0 0 := by
    rw [uBits,uFloor,uSlot,uState]
    exact qHead
  have uFits : u.nr 39 ≤ 2^u.nr 2 := by
    rw [uHigh,uBits]
    have newFits : nextHeight ≤ rowCap := by simpa [nextHeight,readOutput] using capacity
    omega
  obtain ⟨ticks,cost,newNodes,arrived,alive,root,strideOut,result,frame,keep⟩ :=
    schedulerReconcile_worker pre post dispatch childPC slots rowCap u baseRows parents words nodes uBook
      (by rw [uState]) uLive (by rw [uState]; simp) uZero uStart uEnd uLog uFits
      (by rwa [uSlot,registered 59 (by decide) (by decide)]) (by rwa [uBits,registered 59 (by decide) (by decide)])
      (by rwa [uSlot]) uniform uCap uHead (by rwa [uStride,uBits])
      (by rwa [registered 61 (by decide) (by decide),uBits]) (by
        rw [retained]
        simpa only [readOutput,List.length_map,List.length_range,nextHeight] using uHeight)
      uLabels (by rwa [uFloor,registered 19 (by decide) (by decide)])
      (by rwa [registered 19 (by decide) (by decide)]) (by rwa [uFloor]) uVerts
  have projected := replay_projected_rows_filtered trace (projectLedgerEdge parents)
  dsimp only at projected
  have parsedLog : words.filterMap (reconcileLogRow (u.nr 39)) =
      log.filterMap (fun raw => reconcileLogRow (max (old.nm 0) nextHeight) (2*raw.2+(if raw.1 then 1 else 0))) := by
    rw [uHigh,max_comm]
    simp [words,encodeLoggedStore,List.filterMap_map,Function.comp_def]
  rw [uSlot,uHeight,uOldHeight,retained,parsedLog,past,min_comm,max_comm] at result
  have finalRows : SchedulerLedgerContents (f^[ticks] u) (Function.update baseRows (s.nr 1)
      (fun i => (readOutput (activeChildState s childPC))[i]?.bind (projectLedgerEdge parents))) newNodes := by
    simpa only [projected,nextHeight] using result
  have composed : f^[ticks+(b+a)] s = f^[ticks] u := by rw [Function.iterate_add_apply f ticks,Function.iterate_add_apply f b]
  have maxB : b ≤ 7 := by dsimp [b]; split <;> decide
  refine ⟨ticks+(b+a),?_,newNodes,?_⟩
  · rw [uHeight,uOldHeight,uBits] at cost
    simp only [words,List.length_map] at cost
    rw [min_comm,max_comm] at cost
    dsimp [a,nextHeight] at *
    omega
  · rw [composed]
    refine ⟨arrived,alive,root,strideOut.trans (registered 61 (by decide) (by decide)),finalRows,?_,?_⟩
    · have inputFrame : PackedLedgerFrame s u 0 := PackedLedgerFrame.unchanged uNat uReal
      have composedFrame := inputFrame.trans frame uBits uFloor
      simpa only [Nat.zero_le,max_eq_right] using composedFrame
    · intro j safe
      have included : ([2,19,27,28,38,40,41,56,57,58,59,60,61] : List ℕ).Sublist
          [2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] := by decide
      have shape : (j = 1 ∨ j = 2 ∨ 8 < j) ∧ j ∉ ([35,36,39,45,51,52] : List ℕ) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at safe ⊢
        omega
      exact (keep j (included.subset safe)).trans (registered j shape.1 shape.2)

/-- Lift the deterministic reconciliation to the public interaction.
No tape samples or strategy calls occur in the ledger handler. -/
private theorem schedulerReconcile_commits_online (P pre post : OnlineProgram)
    (dispatch childPC slots rowCap n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (old : ArithmeticState) (baseRows : ℕ → ℕ → Option Edge)
    (parents : List ℕ) (log : List (Bool × ℕ))
    (nodes : ℕ → List ℕ) (book : SchedulerLedgerContents s.machine baseRows nodes)
    (layout : P = pre ++ (schedulerReconcileCode pre.length dispatch).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (past : baseRows (s.machine.nr 1) = fun i => (readOutput old)[i]?.bind (projectLedgerEdge parents))
    (trace : ChildStoreTrace old log (activeChildState s.machine childPC)) (oldHeight : s.machine.nr 37 = old.nm 0)
    (logStart : ArithmeticState) (logSegment : ChildLogSegment logStart s.machine log)
    (logBase : logStart.nr 40 = s.machine.nr 38) (logBits : logStart.nr 2 = s.machine.nr 2)
    (logFloor : logStart.nr 56 = s.machine.nr 56)
    (capBits : rowCap ≤ 2^s.machine.nr 2) (oldCap : old.nm 0 ≤ rowCap)
    (slot : 2 ≤ s.machine.nr 1 ∧ s.machine.nr 1 < s.machine.nr 59)
    (bits : s.machine.nr 59 ≤ 2^s.machine.nr 2) (slotsFit : s.machine.nr 1 < slots)
    (uniform : ∀ ctx i, (baseRows ctx i).isSome = true → ctx < slots ∧ i < rowCap)
    (capacity : (readOutput (activeChildState s.machine childPC)).length ≤ rowCap)
    (ledgerStride : s.machine.nr 41 = 8*2^s.machine.nr 2) (childStride : s.machine.nr 61 = 2*2^s.machine.nr 2)
    (labels : ChildArray s.machine.nm (s.machine.nr 19+4) parents.length parents)
    (arrayRoom : s.machine.nr 19+4+parents.length ≤ s.machine.nr 56)
    (separated : 3*(slots*rowCap+1) < s.machine.nr 19+4) (space : 3*(slots*rowCap+1) < s.machine.nr 56)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s.machine childPC)).length),
      let e := (readOutput (activeChildState s.machine childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length) :
    let gap := max (old.nm 0) ((activeChildState s.machine childPC).nm 0) -
      min (old.nm 0) ((activeChildState s.machine childPC).nm 0)
    let rowCost := 28*s.machine.nr 2+197
    let quotient := 1+(s.machine.nr 2+4)*(11+4*(s.machine.nr 2+4))
    let rows i := ((readOutput (activeChildState s.machine childPC))[i]?).bind (projectLedgerEdge parents)
    ∃ ticks ≤ 12*s.machine.nr 2+46+gap*(3+rowCost)+log.length*(23+2*quotient+rowCost), ∃ nodes,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧ t.machine.nr 12 = s.machine.nr 61 ∧
      SchedulerLedgerContents t.machine (Function.update baseRows (s.machine.nr 1) rows) nodes ∧
      PackedLedgerFrame s.machine t.machine (slots*rowCap+1) ∧
      (∀ j, j ∈ ([2,19,27,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  obtain ⟨first,firstAt,lastAt,words⟩ := logSegment
  rw [logBase,logBits,logFloor] at firstAt
  rw [logBits,logFloor] at lastAt words
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  have len : pad.length = pre.length := List.length_replicate
  have effect := schedulerReconcile_commits pad [] dispatch childPC slots rowCap s.machine old baseRows parents log
    nodes book (pc.trans len.symm) live past trace oldHeight first firstAt lastAt words capBits oldCap slot bits
    slotsFit uniform capacity ledgerStride childStride labels arrayRoom separated space vertices
  dsimp only at effect ⊢
  rw [len,List.append_nil] at effect
  obtain ⟨ticks,cost,newNodes,pos,alive,root,stride,packed,frame,keep⟩ := effect
  let code := schedulerReconcileCode pre.length dispatch
  have checked : code.all (fun op => decide (naturalDestination op ≠ some 63 ∧ realDestination op ≠ some 63)) = true := rfl
  have untouched (op : ArithmeticInstruction) (member : op ∈ pad++code) :
      naturalDestination op ≠ some 63 ∧ realDestination op ≠ some 63 := by
    rcases List.mem_append.mp member with padding | instruction
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp padding
      decide
    · simpa using List.all_eq_true.mp checked op instruction
  have tag := (arithmeticRun_preserves_register (p := pad++code) (s := s.machine)
    (r := 63) ticks (fun op h => (untouched op h).1) (fun op h => (untouched op h).2)).1
  refine ⟨ticks,cost,newNodes,?_⟩
  rw [layout,schedulerAbsoluteCore_run pre post _ n m T ε G S ω s ticks running alive]
  refine ⟨rfl,pos,alive,root,stride,packed,frame,?_⟩
  intro j allowed
  by_cases same : j = 63
  · subst j
    exact tag
  · apply keep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed ⊢
    omega

/-- The child callback parks its result and commits exactly the graph
described by that checkpoint before returning to the frame. -/
private theorem schedulerChildCallback_commit (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (dispatch childPC slots rowCap n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (old : ArithmeticState) (baseRows : ℕ → ℕ → Option Edge)
    (parents : List ℕ) (log : List (Bool × ℕ)) (nodes : ℕ → List ℕ)
    (book : SchedulerLedgerContents s.machine baseRows nodes)
    (layout : P = pre ++ (schedulerParkCode pre.length regs).map .core ++
      (schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadataRoom : metadataHead s.machine+9 ≤ s.machine.nr 56)
    (metadataOutput : 3*(slots*rowCap+1) < metadataHead s.machine)
    (past : baseRows (s.machine.nr 1) = fun i => (readOutput old)[i]?.bind (projectLedgerEdge parents))
    (trace : ChildStoreTrace old log (activeChildState s.machine childPC)) (oldHeight : s.machine.nr 37 = old.nm 0)
    (logStart : ArithmeticState) (logSegment : ChildLogSegment logStart s.machine log)
    (logBase : logStart.nr 40 = s.machine.nr 38) (logBits : logStart.nr 2 = s.machine.nr 2)
    (logFloor : logStart.nr 56 = s.machine.nr 56)
    (capBits : rowCap ≤ 2^s.machine.nr 2) (oldCap : old.nm 0 ≤ rowCap)
    (slot : 2 ≤ s.machine.nr 1 ∧ s.machine.nr 1 < s.machine.nr 59)
    (bits : s.machine.nr 59 ≤ 2^s.machine.nr 2) (slotsFit : s.machine.nr 1 < slots)
    (uniform : ∀ ctx i, (baseRows ctx i).isSome = true → ctx < slots ∧ i < rowCap)
    (capacity : (readOutput (activeChildState s.machine childPC)).length ≤ rowCap)
    (ledgerStride : s.machine.nr 41 = 8*2^s.machine.nr 2) (childStride : s.machine.nr 61 = 2*2^s.machine.nr 2)
    (labels : ChildArray s.machine.nm (s.machine.nr 19+4) parents.length parents)
    (arrayRoom : s.machine.nr 19+4+parents.length ≤ s.machine.nr 56)
    (arrayAvoid : s.machine.nr 19+4+parents.length ≤ metadataHead s.machine ∨
      metadataHead s.machine+9 ≤ s.machine.nr 19+4)
    (separated : 3*(slots*rowCap+1) < s.machine.nr 19+4)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s.machine childPC)).length),
      let e := (readOutput (activeChildState s.machine childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length) :
    let gap := max (old.nm 0) ((activeChildState s.machine childPC).nm 0) -
      min (old.nm 0) ((activeChildState s.machine childPC).nm 0)
    let rowCost := 28*s.machine.nr 2+197
    let quotient := 1+(s.machine.nr 2+4)*(11+4*(s.machine.nr 2+4))
    let parkTicks := regs.length*(4*s.machine.nr 2+11)+24
    let rows i := ((readOutput (activeChildState s.machine childPC))[i]?).bind (projectLedgerEdge parents)
    ∃ ticks ≤ parkTicks+(12*s.machine.nr 2+46+gap*(3+rowCost)+log.length*(23+2*quotient+rowCost)), ∃ nodes,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧ t.machine.nr 12 = s.machine.nr 61 ∧
      SchedulerLedgerContents t.machine (Function.update baseRows (s.machine.nr 1) rows) nodes ∧
      StoredChild regs (atContext t.machine (s.machine.nr 1)) (activeChildState s.machine childPC) ∧
      (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) = s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      (∀ (ctx : ℕ), ctx < 2^s.machine.nr 2 → 0 < ctx → ctx ≠ s.machine.nr 1 → ∀ (i : ℕ),
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
        contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
      (∀ i, (∀ k, i ≠ 8*k+1 ∧ i ≠ 8*k+3 ∧ i ≠ 8*k+5) →
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i) ∧
      (∀ i, 3*(slots*rowCap+1) < i → i < s.machine.nr 56 →
        i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
        t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ j, j ∈ ([2,19,27,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let front := pre ++ (schedulerParkCode pre.length regs).map OnlineInstruction.core
  let suffix := (schedulerReconcileCode front.length dispatch).map OnlineInstruction.core ++ post
  let parkTicks := regs.length*(4*s.machine.nr 2+11)+24
  let f := onlineStep P n m 0 T ε G false S ω
  let u := f^[parkTicks] s
  have length : front.length = pre.length+14*regs.length+24 := by simp [front,schedulerParkCode_length,Nat.add_assoc]
  have shape : P = front ++ suffix := by simpa only [front,suffix,length,List.append_assoc] using layout
  have parked := schedulerPark_online P pre suffix regs n m T childPC ε G S ω s
    (by simpa only [front,List.append_assoc] using shape) pc live running (slot.2.trans_le bits) supported metadataRoom
  dsimp only at parked
  obtain ⟨status,atCommit,alive,saved,metadata,keep,low,coordinator,preservedLog,others⟩ := parked
  have uSlot := keep 1 (by decide)
  have uBits := keep 2 (by decide)
  have uFloor := keep 56 (by decide)
  have uActive : 0 < s.machine.nr 1 := by omega
  have oldCount : s.machine.nm 0 ≤ slots*rowCap := book.count_le slots rowCap uniform
  have sameGraph : readOutput u.machine = readOutput s.machine := by
    have cell (i : ℕ) (hi : i ≤ 3*s.machine.nm 0) : u.machine.nm i = s.machine.nm i ∧ u.machine.rm i = s.machine.rm i :=
      low i (by omega) (Or.inl (by omega))
    have count : u.machine.nm 0 = s.machine.nm 0 := (cell 0 (by omega)).1
    simp only [readOutput,count]
    apply List.map_congr_left
    intro i hi
    have inside := List.mem_range.mp hi
    rw [(cell (3*i+1) (by omega)).1,(cell (3*i+2) (by omega)).1,(cell (3*i+3) (by omega)).1,
      (cell i (by omega)).2]
  have sameOutput : readOutput (activeChildState u.machine childPC) = readOutput (activeChildState s.machine childPC) :=
    saved.readOutput
  have uBook := book.preserve_coordinator uBits uFloor (keep 59 (by decide)) sameGraph
    (fun i h => (coordinator i uActive (by intro k equal; omega)).1)
  have uTrace := trace.retarget saved.natMem saved.realMem
  have uLog := logSegment.preserve (keep 40 (by decide)) (by
    intro i hi
    simpa only [logBits,logFloor] using preservedLog i uActive (by simpa only [logBits,logFloor] using hi))
  have uLabels : ChildArray u.machine.nm (u.machine.nr 19+4) parents.length parents := by
    rw [keep 19 (by decide)]
    refine ⟨labels.length_eq,fun i hi => ?_⟩
    have apart : s.machine.nr 19+4+i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ s.machine.nr 19+4+i := by
      rcases arrayAvoid with before | after
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact (low _ (by omega) apart).1.trans (labels.cells i hi)
  have uVertices : ∀ i (hi : i < (readOutput (activeChildState u.machine childPC)).length),
      let e := (readOutput (activeChildState u.machine childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length := by simpa [sameOutput] using vertices
  have uRunning : u.done = false := (congrArg InteractionState.done status).trans running
  obtain ⟨ticks,cost,afterNodes,committed,returned,stillLive,root,finalStride,packed,frame,finalRegs⟩ :=
    schedulerReconcile_commits_online P front post dispatch childPC slots rowCap n m T ε G S ω u old baseRows parents log
      nodes uBook (by simpa only [suffix,List.append_assoc] using shape) (atCommit.trans length.symm) alive uRunning
      (by rwa [uSlot]) uTrace (by rwa [keep 37 (by decide)]) logStart uLog
      (by rwa [keep 38 (by decide)]) (logBits.trans uBits.symm) (logFloor.trans uFloor.symm)
      (by rwa [uBits]) oldCap (by rwa [uSlot,keep 59 (by decide)]) (by rwa [uBits,keep 59 (by decide)])
      (by rwa [uSlot]) uniform (by rwa [sameOutput]) (by rwa [uBits,keep 41 (by decide)])
      (by rwa [uBits,keep 61 (by decide)]) uLabels
      (by rw [keep 19 (by decide),uFloor]; omega) (by rwa [keep 19 (by decide)]) (by rw [uFloor]; omega) uVertices
  let t := f^[ticks] u
  have atCtx : StoredChild regs (atContext u.machine (s.machine.nr 1)) (activeChildState s.machine childPC) := by
    have same : atContext u.machine (s.machine.nr 1) = u.machine := by
      have slotAt : u.machine.nr 1 = s.machine.nr 1 := uSlot
      rw [← slotAt]
      simp only [atContext,Function.update_eq_self]
    simpa only [same] using saved
  have keptStage (ctx : ℕ) (small : ctx < 2^s.machine.nr 2) (positive : 0 < ctx) (i : ℕ) :=
    frame.child ctx (by rwa [uBits]) positive i
  have selected : StoredChild regs (atContext t.machine (s.machine.nr 1)) (activeChildState s.machine childPC) :=
    atCtx.preserve_bank (finalRegs 56 (by decide)) (finalRegs 2 (by decide))
      (funext fun i => (keptStage _ (slot.2.trans_le bits) uActive i).1)
      (funext fun i => (keptStage _ (slot.2.trans_le bits) uActive i).2)
  rw [uSlot,sameOutput] at packed
  have cap := congrArg List.length sameOutput
  have uHeight : (activeChildState u.machine childPC).nm 0 = (activeChildState s.machine childPC).nm 0 := by
    simpa [readOutput] using cap
  refine ⟨ticks+parkTicks,?_,afterNodes,?_⟩
  · rw [uHeight,uBits] at cost
    omega
  · rw [Function.iterate_add_apply f ticks parkTicks]
    refine ⟨?_,returned,stillLive,root,finalStride.trans (keep 61 (by decide)),packed,selected,?_,?_,?_,?_,?_⟩
    · exact administrative_work status committed
    · intro j
      have frameCell := frame.arrays (metadataHead s.machine+j.val) (by omega) (by rw [uFloor]; have := j.isLt; omega)
      exact frameCell.1.trans (metadata j)
    · intro ctx small positive different i
      have middle := keptStage ctx small positive i
      rw [uBits,uFloor] at middle
      exact ⟨middle.1.trans (others ctx small different positive i).1,
        middle.2.trans (others ctx small different positive i).2⟩
    · intro i safe
      have middle := frame.coordinator i (fun k => ⟨(safe k).1,(safe k).2.1⟩)
      rw [uBits,uFloor] at middle
      exact middle.1.trans (coordinator i uActive (fun k => (safe k).2.2)).1
    · intro i high below outside
      have a := frame.arrays i high (by rwa [uFloor])
      have b := low i below outside
      exact ⟨a.1.trans b.1,a.2.trans b.2⟩
    · intro j valid
      exact (finalRegs j valid).trans (keep j (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
        omega))


/-- The public fields a private child callback preserves for the next
frame record. The selected child's metadata is recorded separately. -/


private theorem SchedulerPrivateCommitFrame.directory {slots rowCap : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateCommitFrame slots rowCap s t) (key : ℕ) :
    t.nm (pieceContextAddress t key) = s.nm (pieceContextAddress s key) := by
  have keep := frame.coordinator (2*(2*key)) (by omega)
  simpa [pieceContextAddress,pieceDirectoryAddress,contextBankView,frame.control 2 (by decide),
    frame.control 56 (by decide)] using keep

private theorem SchedulerPrivateCommitFrame.saved_child {slots rowCap ctx : ℕ} {s t q : ArithmeticState}
    {regs : List (Bool × ℕ)} (frame : SchedulerPrivateCommitFrame slots rowCap s t)
    (child : StoredChild regs (atContext s ctx) q) (fit : ctx < 2^s.nr 2) (positive : 0 < ctx) (other : ctx ≠ s.nr 1) :
    StoredChild regs (atContext t ctx) q :=
  child.preserve_bank (frame.control 56 (by decide)) (frame.control 2 (by decide))
    (funext fun i => (frame.others ctx fit positive other i).1)
    (funext fun i => (frame.others ctx fit positive other i).2)

private theorem SchedulerPrivateCommitFrame.metadata {slots rowCap ctx : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateCommitFrame slots rowCap s t) (other : ctx ≠ s.nr 1)
    (above : 3*(slots*rowCap+1) < metadataHead (atContext s ctx)) (below : metadataHead (atContext s ctx)+9 ≤ s.nr 56)
    (j : Fin 9) : t.nm (metadataHead (atContext t ctx)+j.val) = s.nm (metadataHead (atContext s ctx)+j.val) := by
  have heads : metadataHead (atContext t ctx) = metadataHead (atContext s ctx) := by
    simp [metadataHead,atContext,frame.control 57 (by decide)]
  rw [heads]
  apply (frame.arrays _ (by omega) (by have := j.isLt; omega) ?_).1
  have small := j.isLt
  simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1)]
  omega

/-- Run one mounted birth or deletion through its private yield and
commit the result before the root consumes another frame record. -/



private theorem schedulerCallback_no_reentry
    (P pre post : OnlineProgram) (dispatch n m T ticks : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (start : InteractionState)
    (layout : P = pre++(schedulerParkCode pre.length regs).map .core++
      (schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map .core++post)
    (after : pre.length < dispatch)
    (range : ∀ i < ticks, let t := (onlineStep P n m 0 T ε G false S ω)^[i] start
      pre.length ≤ t.machine.pc ∧ t.machine.pc < schedulerCallbackEnd pre.length dispatch regs)
    (done : ((onlineStep P n m 0 T ε G false S ω)^[ticks] start).done = false)
    (live : ((onlineStep P n m 0 T ε G false S ω)^[ticks] start).machine.halted = false) :
    ∀ i, 0 < i → i ≤ ticks →
      pre.length < ((onlineStep P n m 0 T ε G false S ω)^[i] start).machine.pc := by
  let code := (schedulerParkCode pre.length regs).map OnlineInstruction.core ++
    (schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map OnlineInstruction.core
  have splitCode : P = pre++code++post := by simpa only [code,List.append_assoc] using layout
  have core (inst : OnlineInstruction) (member : inst ∈ code) :
      ∃ op, inst = .core op ∧ SchedulerTargetsAtLeast (pre.length+1) (.core op) := by
    have targets := schedulerCallback_targets_after_entry pre.length dispatch regs after _ member
    rcases List.mem_append.mp member with park | reconcile
    · obtain ⟨op,_,rfl⟩ := List.mem_map.mp park
      exact ⟨op,rfl,targets⟩
    · obtain ⟨op,_,rfl⟩ := List.mem_map.mp reconcile
      exact ⟨op,rfl,targets⟩
  apply schedulerRun_window_past_entry _ done live
  intro i inside
  obtain ⟨lower,upper⟩ := range i inside
  have endAt : pre.length+code.length = schedulerCallbackEnd pre.length dispatch regs := by
    simp only [code,schedulerCallbackEnd,List.length_append,List.length_map,Nat.add_assoc]
  rw [← endAt] at upper
  obtain ⟨op,fetch,targets⟩ := schedulerBlock_instruction splitCode core lower upper
  exact ⟨op,fetch,lower,targets⟩

private theorem schedulerChild_to_dispatch (lead tail child parkPre parkPost : OnlineProgram) (regs : List (Bool × ℕ))
    (callback dispatch slots ledgerSlots rowCap n m T cT : ℕ) (ε η : ℝ) (G initial : Graph)
    (S virtualStrategy : Strategy) (ω virtualTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (row : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (parents : List ℕ)
    (layout : compiledSchedulerChild lead callback child tail = parkPre ++
      (schedulerParkCode parkPre.length regs).map .core ++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) dispatch).map .core ++ parkPost)
    (callbackAddress : parkPre.length = callback)
    (pc : s.machine.pc = schedulerChildEntry lead.length child ch.machine.pc)
    (view : ch.machine = activeChildState s.machine ch.machine.pc)
    (input : ChildInputArrays s.machine parents.length initial.length η initial ch.message)
    (log : ChildLogConfigured s.machine) (running : s.done = false)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => virtualTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[i] ch).outputs.length)
    (check : ∀ ticks, let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[ticks] ch
      v.done = false → v.machine.halted = false → child[v.machine.pc]? = some .yield →
      v.outputs = ch.outputs → (readOutput v.machine).length ≤ rowCap ∧
        RegistersSupported regs (pausedYield child parents.length initial.length 0 cT η initial true virtualTape v).machine ∧
        ∀ i (hi : i < (readOutput v.machine).length), let e := (readOutput v.machine)[i]'hi
          e.u < parents.length ∧ e.v < parents.length)
    (book : SchedulerLedgerContents s.machine row nodes)
    (past : row (s.machine.nr 1) = fun i => (readOutput ch.machine)[i]?.bind (projectLedgerEdge parents))
    (oldHeight : s.machine.nr 37 = ch.machine.nm 0) (oldCap : ch.machine.nm 0 ≤ rowCap)
    (logBase : s.machine.nr 40 = s.machine.nr 38) (capBits : rowCap ≤ 2^s.machine.nr 2)
    (slot : 2 ≤ s.machine.nr 1 ∧ s.machine.nr 1 < s.machine.nr 59)
    (bits : s.machine.nr 59 ≤ 2^s.machine.nr 2) (slotsFit : s.machine.nr 1 < ledgerSlots)
    (uniform : ∀ ctx i, (row ctx i).isSome = true → ctx < ledgerSlots ∧ i < rowCap)
    (childStride : s.machine.nr 61 = 2*2^s.machine.nr 2)
    (labels : ChildArray s.machine.nm (s.machine.nr 19+4) parents.length parents)
    (arrayRoom : s.machine.nr 19+4+parents.length ≤ s.machine.nr 56)
    (arrayAvoid : s.machine.nr 19+4+parents.length ≤ metadataHead s.machine ∨
      metadataHead s.machine+9 ≤ s.machine.nr 19+4)
    (metadataRoom : metadataHead s.machine+9 ≤ s.machine.nr 56)
    (separated : 3*(ledgerSlots*rowCap+1) < s.machine.nr 19+4)
    (metadataOutput : 3*(ledgerSlots*rowCap+1) < metadataHead s.machine) :
    let P := compiledSchedulerChild lead callback child tail
    let advance z x := onlineStep P n m 0 T ε G false S (fun _ => x) z
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun z => popActivationTape (schedulerActiveSlot slots z))
    ∃ (k ticks : ℕ) (stores : List (Bool × ℕ)) (afterNodes : ℕ → List ℕ),
      let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[k] ch
      let paused := pausedYield child parents.length initial.length 0 cT η initial true virtualTape v
      let t := (routed^[ticks] (s,tapes)).1
      let gap := max (ch.machine.nm 0) (v.machine.nm 0)-min (ch.machine.nm 0) (v.machine.nm 0)
      let r := 28*s.machine.nr 2+197
      let b := 1+(s.machine.nr 2+4)*(11+4*(s.machine.nr 2+4))
      ticks ≤ (k*(4*s.machine.nr 2+18)+2)+(regs.length*(4*s.machine.nr 2+11)+24)+
        (12*s.machine.nr 2+46+gap*(3+r)+stores.length*(23+2*b+r)) ∧
      stores.length ≤ k ∧ t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.done = false ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 12 = s.machine.nr 61 ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧ v.outputs = ch.outputs ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput paused.machine,v.work+1⟩] ∧
      paused.G = ch.G ∧
      StoredChild regs (atContext t.machine (s.machine.nr 1)) paused.machine ∧
      SchedulerLedgerContents t.machine
        (Function.update row (s.machine.nr 1) (fun i => (readOutput paused.machine)[i]?.bind (projectLedgerEdge parents))) afterNodes ∧
      (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) =
        if j.val = 8 then schedulerChildEntry lead.length child (v.machine.pc+1)
        else s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      SchedulerPrivateCommitFrame ledgerSlots rowCap s.machine t.machine ∧
      (routed^[ticks] (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => virtualTape (v.history.2.2.length+i)) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let slot := schedulerActiveSlot slots s
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(v.history.2.2.length-ch.history.2.2.length)))) ∧
      (∃ visit ≤ ticks,
        let atCallback := ((routed^[visit]) (s,tapes)).1
        atCallback.machine.pc = callback ∧ atCallback.machine.nr 1 = s.machine.nr 1 ∧
        (∀ i < visit, let q := ((routed^[i]) (s,tapes)).1
          lead.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry lead.length child child.length) ∧
        (∀ i : ℕ, visit ≤ i → i < ticks → let q := ((routed^[i]) (s,tapes)).1
          callback ≤ q.machine.pc ∧ q.machine.pc < schedulerCallbackEnd parkPre.length dispatch regs ∧
          q ∉ schedulerDrawStates P ∧
          (callback < t.machine.pc → visit < i → callback < q.machine.pc))) := by
  let P := compiledSchedulerChild lead callback child tail
  let advance z x := onlineStep P n m 0 T ε G false S (fun _ => x) z
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun z => popActivationTape (schedulerActiveSlot slots z))
  let virtual := onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape
  obtain ⟨k,steps,cost,stores,reached⟩ := scheduler_routed_activation slots lead tail child callback n m T
    parents.length initial.length cT ε η G initial true S virtualStrategy s ch tapes virtualTape pc view input
    (slot.2.trans_le bits) log running stream more
  let v := virtual^[k] ch
  let paused := pausedYield child parents.length initial.length 0 cT η initial true virtualTape v
  let u := ((routed^[steps]) (s,tapes)).1
  let unread := ((routed^[steps]) (s,tapes)).2
  obtain ⟨arrived,resume,clock,outputs,graph,message,_,_,snapshot,desc,bank,records,writes,logCost,
    vRunning,vLive,fetch,earlier,vWork,uRunning,uLive,endTapes,counters,nativeWindow,_⟩ := reached
  let nextPC := v.machine.pc+1
  have vRuns : v.done = false := vRunning
  have vLives : v.machine.halted = false := vLive
  have vFetch : child[v.machine.pc]? = some .yield := fetch
  have pausedState : paused.machine = {v.machine with pc := nextPC} := by
    simp [paused,pausedYield,onlineStep,vRuns,vLives,vFetch,nextPC,deliver_empty_message]
  have sameOut : readOutput (activeChildState u.machine nextPC) = readOutput v.machine := by rw [desc,pausedState]; rfl
  obtain ⟨outCap,used,vertices⟩ := check k vRunning vLive fetch earlier
  have currentVertices : ∀ i (hi : i < (readOutput (activeChildState u.machine nextPC)).length),
      let e := (readOutput (activeChildState u.machine nextPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length := by simpa only [sameOut] using vertices
  have width : u.machine.nr 2 = s.machine.nr 2 := bank.control 2 (by decide)
  have floor : u.machine.nr 56 = s.machine.nr 56 := bank.control 56 (by decide)
  have active : u.machine.nr 1 = s.machine.nr 1 := bank.control 1 (by decide)
  have metadataReg : u.machine.nr 57 = s.machine.nr 57 := bank.control 57 (by decide)
  have uHead : metadataHead u.machine = metadataHead s.machine := by rw [metadataHead,metadataHead,metadataReg,active]
  have oldCount : s.machine.nm 0 ≤ ledgerSlots*rowCap := book.count_le ledgerSlots rowCap uniform
  have oldRoom : 3*s.machine.nm 0 < s.machine.nr 56 := by omega
  have uBook := book.after_child bank (by omega) oldRoom
  have uTrace : ChildStoreTrace ch.machine stores (activeChildState u.machine nextPC) := by
    apply writes.retarget <;> rw [desc,pausedState]
  have uLabels : ChildArray u.machine.nm (u.machine.nr 19+4) parents.length parents := by
    rw [bank.control 19 (by decide)]
    refine ⟨labels.length_eq,fun i hi => ?_⟩
    exact (bank.natCell _ (by omega)).trans (labels.cells i hi)
  let park := (schedulerParkCode parkPre.length regs).map OnlineInstruction.core
  let reconcile := (schedulerReconcileCode (parkPre.length+14*regs.length+24) dispatch).map OnlineInstruction.core
  let guards := List.replicate parkPre.length (OnlineInstruction.core .halt)
  let guarded := bernsteinGuardedBlock parkPre.length (park++reconcile)
  have guardLength : guards.length = parkPre.length := by simp [guards]
  have guardLayout : guarded = guards ++ (schedulerParkCode guards.length regs).map .core ++
      (schedulerReconcileCode (guards.length+14*regs.length+24) dispatch).map .core ++ [] := by
    simp only [guardLength,guarded,bernsteinGuardedBlock,guards,park,reconcile,List.append_nil,List.append_assoc]
  obtain ⟨extra,extraCost,nextNodes,committed,returned,alive,root,stride,packed,stored,metadata,others,coord,arrays,keep⟩ :=
    schedulerChildCallback_commit guarded guards [] regs dispatch nextPC ledgerSlots rowCap n m T ε G S ω u ch.machine row
      parents stores nodes uBook guardLayout (arrived.trans (guardLength.trans callbackAddress).symm) uLive uRunning (by rwa [desc])
      (by rwa [uHead,floor]) (by rwa [uHead]) (by rwa [active]) uTrace (by rwa [bank.control 37 (by decide)])
      s.machine records (by rwa [bank.control 38 (by decide)]) width.symm floor.symm
      (by rwa [width]) oldCap (by rwa [active,bank.control 59 (by decide)]) (by rwa [width,bank.control 59 (by decide)])
      (by rwa [active]) uniform (by rwa [sameOut]) (by rw [bank.control 41 (by decide),width]; exact log.stride)
      (by rwa [bank.control 61 (by decide),width]) uLabels
      (by rwa [bank.control 19 (by decide),floor]) (by rwa [bank.control 19 (by decide),uHead])
      (by rwa [bank.control 19 (by decide)]) currentVertices
  have installedLayout : P = parkPre++(park++reconcile)++parkPost := by
    simpa only [park,reconcile,List.append_assoc] using layout
  have parkedGuard := bernsteinGuardedBlock_quiet parkPre (park++reconcile) parkPost slots n m T
    ε G S ω u unread extra [] (by simp)
  dsimp only at parkedGuard
  rw [← installedLayout] at parkedGuard
  have guardRunning : ((onlineStep guarded n m 0 T ε G false S ω)^[extra] u).done = false := by
    rw [committed]
    exact uRunning
  have guardHistory : ((onlineStep guarded n m 0 T ε G false S ω)^[extra] u).history.2.2 = u.history.2.2 := by
    have same := congrArg (fun q : InteractionState => q.history.2.2) committed
    exact same
  obtain ⟨quiet,_⟩ := parkedGuard guardRunning alive guardHistory
  have ⟨agrees,inRange⟩ := bernsteinGuardedBlock_transfer parkPre (park++reconcile) parkPost n m T ε G S ω u extra
    guardRunning alive
  rw [← installedLayout] at agrees inRange
  have endpoint : (onlineStep P n m 0 T ε G false S ω)^[extra] u =
      (onlineStep guarded n m 0 T ε G false S ω)^[extra] u := agrees extra le_rfl
  rw [← endpoint] at committed returned alive root stride packed stored metadata others coord arrays keep
  let t := (onlineStep P n m 0 T ε G false S ω)^[extra] u
  have status : t = {u with machine := t.machine, work := u.work+extra} := committed
  have sameHistory : t.history.2.2 = u.history.2.2 := by
    have same := congrArg (fun q : InteractionState => q.history.2.2) status
    exact same
  have routedCommit := schedulerRouted_of_no_draw slots P n m T ε G S u unread ω extra sameHistory
  have all : routed^[extra+steps] (s,tapes) = (t,unread) := by
    rw [Function.iterate_add_apply routed extra steps]
    exact routedCommit
  have updatedWork : t.work = s.work+(extra+steps) := by
    have elapsed : t.work = u.work+extra := congrArg InteractionState.work status
    rw [elapsed,clock]
    omega
  have gap : (activeChildState u.machine nextPC).nm 0 = v.machine.nm 0 := by
    simpa [readOutput] using congrArg List.length sameOut
  have outAt : readOutput (activeChildState u.machine v.machine.pc) = readOutput paused.machine := by
    have same : readOutput (activeChildState u.machine v.machine.pc) = readOutput (activeChildState u.machine nextPC) := rfl
    exact same.trans (congrArg readOutput desc)
  refine ⟨k,extra+steps,stores,nextNodes,?_⟩
  dsimp only
  rw [all]
  dsimp only
  refine ⟨?_,logCost,returned,alive,?_,root,stride.trans (bank.control 61 (by decide)),updatedWork,?_,?_,?_,
    vRunning,vLive,fetch,earlier,?_,?_,
    ?_,?_,?_,⟨?_,?_,?_,?_,?_⟩,endTapes,?_,?_⟩
  · rw [width,gap] at extraCost
    change extra+steps ≤ (k*(4*s.machine.nr 2+18)+2)+(regs.length*(4*s.machine.nr 2+11)+24)+
      (12*s.machine.nr 2+46+(max (ch.machine.nm 0) (v.machine.nm 0)-min (ch.machine.nm 0) (v.machine.nm 0)) *
        (3+(28*s.machine.nr 2+197))+stores.length*(23+2*(1+(s.machine.nr 2+4)*(11+4*(s.machine.nr 2+4)))+(28*s.machine.nr 2+197)))
    omega
  · exact (congrArg InteractionState.done status).trans uRunning
  · exact (congrArg InteractionState.outputs status).trans outputs
  · exact (congrArg InteractionState.G status).trans graph
  · exact (congrArg InteractionState.message status).trans message
  · change paused.outputs = ch.outputs ++ [⟨v.G,readOutput paused.machine,v.work+1⟩]
    rw [← outAt]
    exact snapshot
  · have old := onlineRun_same_outputs_graph ch k earlier
    have visible := pausedYield_visible_frame (n := parents.length) (m := initial.length)
      (b := 0) (T := cT) (ε := η) (G := initial) (dec := true) (ω := virtualTape) vRuns vLives vFetch
    exact visible.2.1.trans old
  · change StoredChild regs (atContext t.machine (s.machine.nr 1)) paused.machine
    rw [← active,← desc]
    exact stored
  · change SchedulerLedgerContents t.machine
      (Function.update row (s.machine.nr 1) (fun i => (readOutput paused.machine)[i]?.bind (projectLedgerEdge parents))) nextNodes
    rw [← active,← desc]
    exact packed
  · intro j
    rw [← uHead,metadata]
    by_cases saved : j.val = 8
    · have index : j = 8 := Fin.ext (by simpa using saved)
      subst j
      simpa [childMetadataRegisters] using resume
    · rw [if_neg saved]
      apply bank.control
      fin_cases j <;> (try decide) <;> contradiction
  · intro ctx small positive different i
    have prior := bank.privateCell ctx small different i (Or.inl (Nat.ne_of_gt positive))
    have later := others ctx (by rwa [width]) positive (by rwa [active]) i
    rw [width,floor] at later
    exact ⟨later.1.trans prior.1,later.2.trans prior.2⟩
  · intro i safe
    have middle := coord i safe
    rw [width,floor] at middle
    exact middle.trans (bank.privateCell 0 (by positivity) (by omega) i (Or.inr fun k => (safe k).2.2)).1
  · intro i high below outside
    have middle := arrays i high (by rwa [floor]) (by rwa [uHead])
    exact ⟨middle.1.trans (bank.natCell i below),middle.2.trans (bank.realCell i below)⟩
  · intro j safe
    have included : ([2,19,28,38,41,56,57,58,59,60,61,63] : List ℕ).Sublist
        [2,19,27,28,38,40,41,56,57,58,59,60,61,63] := by decide
    exact (keep j (included.subset safe)).trans (bank.control j (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      omega))
  · have native : u.machine.rr 62 = s.machine.rr 62 :=
      bernsteinNative_strength lead tail child callback slots n m T steps ε G S s tapes nativeWindow
    have callbackKeeps : t.machine.rr 62 = u.machine.rr 62 :=
      bernsteinCallback_strength P parkPre parkPost dispatch n m T extra regs ε G S ω u
        (by simpa only [List.map_append,List.append_assoc] using layout)
        (fun i before => by simpa only [List.map_append,park,reconcile] using inRange i before)
    exact callbackKeeps.trans native
  · intro full seen start
    let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
    let next := Function.update seen (schedulerActiveSlot slots s)
      (seen (schedulerActiveSlot slots s)+(v.history.2.2.length-ch.history.2.2.length))
    change counter^[extra+steps] (s,seen) = (t,next)
    rw [Function.iterate_add_apply counter extra steps,counters full seen start]
    exact schedulerCounter_of_no_draw slots P n m T ε G S u full next ω extra sameHistory
  · refine ⟨steps,by omega,arrived,active,nativeWindow,?_⟩
    intro i past before
    let elapsed := i-steps
    have elapsedBound : elapsed < extra := by dsimp [elapsed]; omega
    have split : routed^[i] (s,tapes) = routed^[elapsed] (u,unread) := by
      rw [show i = elapsed+steps by dsimp [elapsed]; omega,Function.iterate_add_apply]
    have raw := schedulerRouted_of_no_draw slots P n m T ε G S u unread ω elapsed
      (bernstein_no_draw_prefix P n m T ε G S ω u
        sameHistory elapsed elapsedBound.le)
    change callback ≤ (routed^[i] (s,tapes)).1.machine.pc ∧
      (routed^[i] (s,tapes)).1.machine.pc < schedulerCallbackEnd parkPre.length dispatch regs ∧
      (routed^[i] (s,tapes)).1 ∉ schedulerDrawStates P ∧
      (callback < t.machine.pc → steps < i → callback < (routed^[i] (s,tapes)).1.machine.pc)
    rw [split]
    refine ⟨by rw [raw,← callbackAddress]; exact (inRange elapsed elapsedBound).1,?_,
      quiet.no_draw elapsed elapsedBound,?_⟩
    · rw [raw]
      simpa only [schedulerCallbackEnd,park,reconcile,List.length_append,List.length_map,Nat.add_assoc]
        using (inRange elapsed elapsedBound).2
    · intro destination later
      have advances : parkPre.length < dispatch := by simpa only [callbackAddress,← returned] using destination
      rw [raw,← callbackAddress]
      exact schedulerCallback_no_reentry P parkPre parkPost dispatch n m T extra regs ε G S ω u layout advances
        (fun j bound => by
          have fit := inRange j bound
          simpa only [schedulerCallbackEnd,park,reconcile,List.length_append,List.length_map,Nat.add_assoc] using fit)
        ((congrArg InteractionState.done status).trans uRunning) alive elapsed (by dsimp [elapsed]; omega) elapsedBound.le

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private readIndexedRow from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private ledgerInsertRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private encodeLoggedStore from Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

theorem solution : scheduler_child_commit_proposition :=
  ⟨@schedulerPark_online,
    @schedulerReconcile_stepRow,
    @schedulerReconcile_commits,
    @schedulerReconcile_commits_online,
    @schedulerChildCallback_commit,
    @SchedulerPrivateCommitFrame.directory,
    @SchedulerPrivateCommitFrame.saved_child,
    @SchedulerPrivateCommitFrame.metadata,
    @schedulerChild_to_dispatch⟩

#print axioms solution
