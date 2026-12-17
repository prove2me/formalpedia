-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_dense_initial_prefix_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-17T00:54:27.71558+00:00
-- url     : https://prove2.me/submissions/1985d331-488e-4817-bd26-8686c68470c8

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_84.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_placement
import Theorems.hex_5e.hex_13.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_routing_specifications
import Theorems.hex_d4.hex_81.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_restore_specifications
import Theorems.hex_aa.hex_3a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_layout_specifications
import Theorems.hex_75.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_execution_specifications
import Theorems.hex_7e.hex_ec.Thm_AdaptiveRefresh_Main_Reduction_scheduler_program_entry_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_dc.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_coordinator_layout_specifications
import Theorems.hex_88.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_linked_program_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private registerStorePrelude from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private frameAddressSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameStrideSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameCursorFinish from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private metadataTransfers from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

set_option linter.defProp false in
private abbrev scheduler_native_activation_specifications := @scheduler_installed_runs_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_first_decomposition_specifications := @scheduler_installed_runs_specifications.2.2

set_option linter.defProp false in
private abbrev schedulerCounter_of_no_draw := @scheduler_native_activation_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev onlineStep_live_work := @scheduler_native_activation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_first_decomposition := @scheduler_first_decomposition_specifications.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_delivery_certificate_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_source_checkpoint_specifications := @scheduler_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev scheduler_replay_invariant_specifications := @scheduler_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_archive_specifications := @scheduler_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinFirstParked_ordinal := @scheduler_delivery_certificate_specifications.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinMonitor_advance_counter := @scheduler_delivery_certificate_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinObserve_first_callback := @scheduler_delivery_certificate_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinParkedTape := @scheduler_delivery_certificate_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinSource_firstFrame := @scheduler_source_checkpoint_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev apply_initial_births := @scheduler_replay_invariant_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.skip_batches := @scheduler_replay_invariant_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayMemory.administrative := @scheduler_replay_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_execute_normalized_frame := @scheduler_replay_frame_batch_specifications.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.forget_authority := @scheduler_sampler_archive_specifications.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.output_rows := @scheduler_sampler_archive_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.transport := @scheduler_sampler_archive_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.count_le := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.rows_bound := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev bernsteinRouted_closed_prefix := @scheduler_quiet_control_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerInitialReplayInput.start := @scheduler_initial_report_routing_specifications.2.2

set_option linter.defProp false in
private abbrev schedulerInitialReport_routed := @scheduler_initial_report_routing_specifications.1

set_option linter.defProp false in
private abbrev schedulerInitialGate_online := @scheduler_initial_restore_specifications.2.2

set_option linter.defProp false in
private abbrev frameRecordCount_ge_length := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev frameScan_init_to_replay := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev advanceFrameReplay_survivors := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev noDraw_of_equal_count := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev RegistersSupported.mono := @scheduler_child_context_specifications.1

set_option linter.defProp false in
private abbrev StoredChild.readOutput := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.same_banks := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev switchRegisters_le_withStrength := @scheduler_child_context_specifications.2.2.1

set_option linter.defProp false in
private abbrev switchRegisters_support := @scheduler_child_context_specifications.2.2.2.2.2.2.2.1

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
private abbrev PieceBatch.initialSampler_matches := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev initialSamplerEdits_fold := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev initialSamplerEdits_onlyBirths := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev denseBoundary_capacity_lt_two_pow_bits := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev denseBoundary_checkpoints_of_grouped_edits := @piece_batch_specifications.2.2.1

set_option linter.defProp false in
private abbrev denseBoundary_pieceEditRecords_sum_of_decode := @piece_batch_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev initialReplay_onlineStep_control_register := @scheduler_child_context_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev ChildInputArrays.preserve_ranges := @scheduler_child_input_specifications.{0, 0}.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerCallback_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduledUnweightedProgram_passes_split := @scheduler_linked_program_specifications.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_coordinator_blocks := @scheduler_initialized_layout_specifications.1

set_option linter.defProp false in
private abbrev schedulerDecompositionCallback_ready := @scheduler_frame_execution_specifications.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerDecompositionCallback_targets_after_entry := @scheduler_program_entry_specifications.2.2.1

set_option linter.defProp false in
private abbrev bernsteinScheduler_coordinator_le_length := @scheduler_program_entry_specifications.2.2.2.2.2.1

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

theorem SamplerMatchesPiece.initial {pieces : List PieceBatch}
    (sublist : ∀ b ∈ pieces, b.checkpoint.live.Sublist b.checkpoint.birth) :
    List.Forall₂ SamplerMatchesPiece pieces (pieces.map PieceBatch.initialSampler) := by
  induction pieces with
  | nil => exact .nil
  | cons b rest ih =>
    exact .cons (b.initialSampler_matches (sublist b (by simp)))
      (ih (fun p hp => sublist p (List.mem_cons_of_mem _ hp)))

private theorem checkpoint_advance {batches : List PieceBatch} {edit : PieceEdit} {next : List ExpanderPiece}
    (h : applyPieceEdit (batches.map PieceBatch.checkpoint) edit = some next) :
    (advancePieceBatches batches edit).map PieceBatch.checkpoint = next := by
  have one : applyPieceEdits (batches.map PieceBatch.checkpoint) [edit] = some next := by
    simp [applyPieceEdits, h]
  simpa only [List.foldl_cons, List.foldl_nil] using denseBoundary_checkpoints_of_grouped_edits one

private def BernsteinReplayEdits.advance {scan : FrameScanState} {edit : PieceEdit} {rest : List PieceEdit}
    {final : List PieceBatch} (ready : BernsteinReplayEdits scan (edit::rest) final) :
    BernsteinReplayEdits (advanceFrameReplay scan edit) rest final := by
  refine ⟨advancePieceBatches ready.logical edit,?_,?_,ready.finish⟩
  · exact (congrArg (fun previous => advanceFrameReplay previous edit) ready.identity).trans
      (advanceFrameReplay_survivors edit rest ready.logical)
  · have pending := ready.pending
    simp only [applyPieceEdits] at pending
    cases applied : applyPieceEdit (ready.logical.map PieceBatch.checkpoint) edit with
    | none => simp [applied] at pending
    | some next =>
       rw [applied] at pending
       change applyPieceEdits next rest = _ at pending
       rw [checkpoint_advance applied]
       exact pending

private def BernsteinRootBuffers.from_callback
    {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s t parked : ArithmeticState} {msg : EncodedUpdate}
    (stored : StoredChild regs (atContext t 1) parked)
    (arrays : ChildInputArrays s n m φ G msg)
    (pc : s.nr 54 = schedulerChildEntry entry decomposer parked.pc)
    (floor : t.nr 56 = s.nr 56)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t 1)+j.val) =
      s.nr (childMetadataRegisters[j.val]'j.isLt))
    («protected» : ∀ i < s.nr 56, metadataHead (atContext t 1)+9 ≤ i →
        t.nm i = s.nm i ∧ t.rm i = s.rm i)
    (afterMetadata : ∀ j, 17 ≤ j → j ≤ 20 → metadataHead (atContext t 1)+9 ≤ s.nr j)
    (separateN : s.nr 17+s.nr 21 ≤ s.nr 19) (separateR : s.nr 18+s.nr 22 ≤ s.nr 20)
    (roomN : s.nr 19+4 ≤ s.nr 56) (roomR : s.nr 20+1 ≤ s.nr 56) :
    BernsteinRootBuffers decomposer entry regs n m φ G t parked where
  buffer := {s with nm := t.nm,rm := t.rm}
  oldMessage := msg
  parked := stored
  input := by
    apply arrays.preserve_ranges
    · intro _ _
      rfl
    · rfl
    · intro j lower upper i base hi
      exact («protected» i hi ((afterMetadata j lower upper).trans base)).1
    · intro j lower upper i base hi
      exact («protected» i hi ((afterMetadata j lower upper).trans base)).2
  nativePC := pc
  naturalBank := rfl
  realBank := rfl
  floor := floor.symm
  descriptor := metadata
  arraysNat := separateN
  arraysReal := separateR
  updateNat := roomN
  updateReal := roomR

@[simp] private theorem checkpoint_fold_key (ids : List ℕ) (p : ExpanderPiece) :
    (ids.foldr (fun id p => eraseFromPiece p id) p).key = p.key := by
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

@[simp] private theorem PieceBatch.initialReplay_checkpoint_key (batch : PieceBatch) :
    batch.checkpoint.key = batch.start.key :=
  checkpoint_fold_key batch.erasedRev batch.start

theorem PieceBatch.initialReplay_checkpoint_live_sublist (batch : PieceBatch) :
    batch.checkpoint.live.Sublist batch.start.live := by
  rcases batch with ⟨start, ids⟩
  induction ids with
  | nil => exact List.Sublist.refl _
  | cons id ids ih =>
    exact List.filter_sublist.trans ih

private theorem BernsteinRootBufferFrame.of_arrays {buffer s t : ArithmeticState}
    (floor : t.nr 56 = s.nr 56) (metadata : t.nr 57 = s.nr 57)
    (unchanged : ∀ i,
      (metadataHead (atContext s 1) ≤ i ∧ i < metadataHead (atContext s 1)+9) ∨
        (∃ j, 17 ≤ j ∧ j ≤ 20 ∧ buffer.nr j ≤ i ∧ i < buffer.nr j+buffer.nr (j+4)) →
      t.nm i = s.nm i ∧ t.rm i = s.rm i) : BernsteinRootBufferFrame buffer s t :=
  ⟨floor,metadata,fun j => (unchanged _ (.inl ⟨by omega,by have := j.isLt; omega⟩)).1,
    fun j lo hi i start stop => unchanged i (.inr ⟨j,lo,hi,start,stop⟩)⟩

private theorem schedulerStep_preserves_slot
    {P : OnlineProgram} {n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {q : InteractionState} {op : ArithmeticInstruction}
    (fetch : P[q.machine.pc]? = some (.core op))
    (unchanged : destination (.core op) ≠ some (false,1)) :
    (onlineStep P n m 0 T ε G false S ω q).machine.nr 1 = q.machine.nr 1 := by
  apply initialReplay_onlineStep_control_register P n m 0 T ε G false S ω q 1
  intro actual read
  have same : actual = .core op := Option.some.inj (read.symm.trans fetch)
  simpa only [same] using unchanged

private theorem schedulerRun_window_preserves_slot
    {P : OnlineProgram} {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {q : InteractionState}
    (scope : ∀ i < ticks,
      ∃ op : ArithmeticInstruction,
        P[((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc]? = some (.core op) ∧
        destination (.core op) ≠ some (false,1)) :
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.nr 1 = q.machine.nr 1 := by
  intro i bound
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨op,fetch,unchanged⟩ := scope i (by omega)
    rw [Function.iterate_succ_apply',schedulerStep_preserves_slot fetch unchanged]
    exact ih (by omega)

/-- A live arithmetic step inside a block moves past the block entry when
all of its explicit branch targets are past the entry. -/
private theorem schedulerOnline_core_above
    {P : OnlineProgram} {base n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {q : InteractionState} {op : ArithmeticInstruction}
    (fetch : P[q.machine.pc]? = some (.core op))
    (inside : base ≤ q.machine.pc)
    (targets : SchedulerTargetsAtLeast (base+1) (.core op))
    (running : q.done = false) (live : q.machine.halted = false)
    (stillLive : (onlineStep P n m 0 T ε G false S ω q).machine.halted = false) :
    base < (onlineStep P n m 0 T ε G false S ω q).machine.pc := by
  cases op <;>
    simp_all [onlineStep,arithmeticStep,SchedulerTargetsAtLeast] <;> split_ifs <;> omega

private theorem schedulerRun_window_past_entry
    {P : OnlineProgram} {base n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {s : InteractionState}
    (scope : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      ∃ op : ArithmeticInstruction, P[q.machine.pc]? = some (.core op) ∧ base ≤ q.machine.pc ∧
        SchedulerTargetsAtLeast (base+1) (.core op))
    (running : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.halted = false) :
    ∀ i, 0 < i → i ≤ ticks → base < ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc := by
  let step := onlineStep P n m 0 T ε G false S ω
  have active (i : ℕ) (bound : i ≤ ticks) :
      (step^[i] s).done = false ∧ (step^[i] s).machine.halted = false := by
    by_cases stopped : (step^[i] s).done = true ∨ (step^[i] s).machine.halted = true
    · have fixed := bernsteinStopped_at_later P n m T ε G S ω s bound stopped
      change step^[ticks] s = step^[i] s at fixed
      rw [← fixed] at stopped
      change (step^[ticks] s).done = false at running
      change (step^[ticks] s).machine.halted = false at live
      simp [running,live] at stopped
    · exact ⟨Bool.eq_false_of_not_eq_true (fun eq => stopped (Or.inl eq)),
        Bool.eq_false_of_not_eq_true (fun eq => stopped (Or.inr eq))⟩
  intro i positive within
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have before : j < ticks := by omega
  obtain ⟨op,fetch,bounds,targets⟩ := scope j before
  obtain ⟨on,ready⟩ := active j before.le
  have nextLive := (active j.succ within).2
  rw [Function.iterate_succ_apply'] at nextLive ⊢
  exact schedulerOnline_core_above fetch bounds targets on ready nextLive

private theorem schedulerBlock_instruction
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

private theorem schedulerBlock_slot_instruction
    {P pre block post : OnlineProgram} (layout : P = pre++block++post)
    (scope : ∀ inst ∈ block, ∃ op : ArithmeticInstruction,
      inst = .core op ∧ destination (.core op) ≠ some (false,1))
    {pc : ℕ} (lower : pre.length ≤ pc) (upper : pc < pre.length+block.length) :
    ∃ op : ArithmeticInstruction, P[pc]? = some (.core op) ∧ destination (.core op) ≠ some (false,1) :=
  schedulerBlock_instruction layout scope lower upper

private theorem schedulerResumeDispatch_window_slot
    {P pre post : OnlineProgram} {targets : List ℕ} {n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre++(resumeDispatchCode pre.length targets).map OnlineInstruction.core++post)
    (inside : ∀ i < ticks,
      let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc
      pre.length ≤ pc ∧ pc < pre.length+(resumeDispatchCode pre.length targets).length) :
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.nr 1 = s.machine.nr 1 := by
  have writes (base : ℕ) (addresses : List ℕ) :
      ∀ op ∈ resumeDispatchCode base addresses, destination (.core op) ≠ some (false,1) := by
    induction addresses generalizing base with
    | nil => simp [resumeDispatchCode,destination,writtenRegister]
    | cons address rest ih =>
      intro op member
      simp only [resumeDispatchCode,List.cons_append,List.nil_append,List.mem_cons] at member
      rcases member with rfl|rfl|rfl|later
      · simp [destination,writtenRegister]
      · simp [destination,writtenRegister]
      · simp [destination,writtenRegister]
      · exact ih _ _ later
  apply schedulerRun_window_preserves_slot
  intro i before
  obtain ⟨low,high⟩ := inside i before
  apply schedulerBlock_slot_instruction layout _ low (by simpa only [List.length_map] using high)
  intro inst member
  obtain ⟨op,found,rfl⟩ := List.mem_map.mp member
  exact ⟨op,rfl,writes pre.length targets op found⟩

private theorem relocateBranch_keeps_destination (base : ℕ) (op : ArithmeticInstruction) :
    destination (.core (relocateBranch base op)) = destination (.core op) := by
  cases op <;> rfl

private theorem contextAddress_keeps_slot (op : ArithmeticInstruction) (member : op ∈ contextAddressCode) :
    destination (.core op) ≠ some (false,1) := by
  simp only [contextAddressCode,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem park_keeps_slot (base : ℕ) (regs : List (Bool × ℕ)) :
    ∀ op ∈ schedulerParkCode base regs, destination (.core op) ≠ some (false,1) := by
  have saved : ∀ pc : ℕ, ∀ op ∈ saveChildRegistersCode pc regs,
      destination (.core op) ≠ some (false,1) := by
    induction regs with
    | nil => simp [saveChildRegistersCode]
    | cons reg rest ih =>
      intro pc op member
      obtain ⟨isReal,r⟩ := reg
      simp only [saveChildRegistersCode,List.mem_append] at member
      rcases member with current | later
      · obtain ⟨raw,found,rfl⟩ := List.mem_map.mp current
        rw [relocateBranch_keeps_destination]
        rw [registerStoreCode,List.mem_append] at found
        rcases found with beforeMemory | memory
        · cases isReal <;>
            simp only [registerStorePrelude,Bool.false_eq_true,if_false,if_true,
              List.mem_cons,List.not_mem_nil,or_false] at beforeMemory <;>
            rcases beforeMemory with rfl|rfl|rfl|rfl <;> simp [destination,writtenRegister]
        · obtain ⟨mem,member,rfl⟩ := List.mem_map.mp memory
          rw [relocateBranch_keeps_destination]
          rw [contextMemoryCode,List.mem_append] at member
          rcases member with address | access
          · exact contextAddress_keeps_slot _ address
          · obtain rfl := List.mem_singleton.mp access
            cases isReal <;> decide
      · exact ih _ _ later
  intro op member
  rcases List.mem_append.mp member with bank | descriptor
  · exact saved _ _ bank
  · obtain ⟨raw,found,rfl⟩ := List.mem_map.mp descriptor
    rw [relocateBranch_keeps_destination]
    rw [metadataCode,List.mem_append] at found
    rcases found with address | transfer
    · simp only [metadataAddressCode,List.mem_cons,List.not_mem_nil,or_false] at address
      rcases address with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [metadataTransfers,List.mem_flatMap] at transfer
      obtain ⟨r,_,ins⟩ := transfer
      simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at ins
      rcases ins with rfl | rfl <;> simp [destination,writtenRegister]

private theorem schedulerDecompositionCallback_keeps_slot (base dispatch : ℕ) (regs : List (Bool × ℕ)) :
    ∀ inst ∈ schedulerDecompositionCallback base dispatch regs, ∃ op : ArithmeticInstruction,
      inst = .core op ∧ destination (.core op) ≠ some (false,1) := by
  intro inst member
  simp only [schedulerDecompositionCallback,List.mem_append] at member
  rcases member with (park | frame) | jump
  · obtain ⟨op,found,rfl⟩ := List.mem_map.mp park
    exact ⟨op,rfl,park_keeps_slot _ _ _ found⟩
  · obtain ⟨op,found,rfl⟩ := List.mem_map.mp frame
    refine ⟨_,rfl,?_⟩
    rw [relocateBranch_keeps_destination]
    simp only [contextFrameStartCode,List.mem_append] at found
    rcases found with (((setup|address)|stride)|address)|finish
    · simp only [frameAddressSetup,List.mem_cons,List.not_mem_nil,or_false] at setup
      rcases setup with rfl|rfl <;> decide
    · obtain ⟨raw,member,rfl⟩ := List.mem_map.mp address
      rw [relocateBranch_keeps_destination]
      exact contextAddress_keeps_slot raw member
    · simp only [frameStrideSetup,List.mem_cons,List.not_mem_nil,or_false] at stride
      rcases stride with rfl|rfl|rfl|rfl <;> decide
    · obtain ⟨raw,member,rfl⟩ := List.mem_map.mp address
      rw [relocateBranch_keeps_destination]
      exact contextAddress_keeps_slot raw member
    · simp only [frameCursorFinish,List.mem_cons,List.not_mem_nil,or_false] at finish
      rcases finish with rfl|rfl <;> decide
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at jump
    rcases jump with rfl|rfl|rfl <;> exact ⟨_,rfl,by simp [destination,writtenRegister]⟩

private theorem bernsteinFirstReport_normalize
    (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (replay childPC bits floor slots n m T : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (edits : List PieceEdit) (final : List ExpanderPiece)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length replay)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length replay).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor)
    (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (rowsAt : readOutput (activeChildState s.machine childPC) = rows)
    (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits [] edits = some final) (space : rows.length+4 ≤ 2^bits)
    (firstTag : s.machine.nr 63 = 0) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    ∃ callbackTicks normalizeTicks,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7 ∧
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
      SchedulerInitialReplayInput replay childPC bits floor (edits.foldl advancePieceBatches []) t.1 ∧
      SchedulerSavedInitialReport origin.machine t.1.machine ∧
      t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
      t.2 = tapes ∧ t.1.machine.nr 63 = 1 ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.1.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.1.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
      origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
      (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
        s.machine.nr (childMetadataRegisters[j.val]'(j.isLt.trans_le (by decide : 9 ≤ childMetadataRegisters.length)))) ∧
      (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
        origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
      origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = rows.length ∧
      (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
      t.1.machine.nr 61 = 2*2^bits ∧
      (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
        normalizePre.length ≤ v.machine.pc ∧
        v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length replay).length) ∧
      t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
      (∀ forbidden,
        (forbidden < callbackPre.length ∨
          callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
        (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
        ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
        v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
        (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
          callbackPre.length < replay → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62 := by
  let run := onlineStep P n m 0 T ε G false S ω
  let step := bernsteinRoutedStep slots P n m T ε G S
  let k := regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3
  let p := run^[k] s
  let q := run^[2] p
  have widthFits : s.machine.nr 1 < 2^s.machine.nr 2 := by rw [slot,width]; omega
  have callbackRun := schedulerDecompositionCallback_ready callbackPre callbackPost regs gatePre.length childPC n m T
    ε G S ω s pc live running widthFits supported (by rwa [offset])
  simp only [← callback,width] at callbackRun
  obtain ⟨pStatus,pPC,pLive,parked,pCount,pCursor,pStride,pRootStride,pSlot,pBits,pFloor,low,coord,controls,descriptor,images,pStrength⟩ := callbackRun
  change p = {s with machine := p.machine,work := s.work+k} at pStatus
  change StoredChild regs p.machine (activeChildState s.machine childPC) at parked
  change p.machine.nr 1 = s.machine.nr 1 at pSlot
  change p.machine.nr 2 = bits at pBits
  rw [← width] at pBits
  change p.machine.nr 56 = s.machine.nr 56 at pFloor
  change p.machine.nr 60 = _ at pCount
  change p.machine.nr 28 = _ at pCursor
  change p.machine.nr 12 = 2*2^bits at pStride
  change p.machine.nr 61 = 2*2^bits at pRootStride
  have pRunning : p.done = false := (congrArg InteractionState.done pStatus).trans running
  have enter := schedulerInitialGate_online P gatePre gatePost 0 normalizePre.length replay n m T ε G S ω p
    gate pPC pLive pRunning
  have tagged : p.machine.nr 63 = 0 := (controls 63 (by decide)).trans firstTag
  simp only [tagged,le_refl,if_true] at enter
  change q = _ at enter
  have qReg (r : ℕ) (other : r ≠ 8) : q.machine.nr r = p.machine.nr r := by
    rw [enter]
    exact Function.update_of_ne other _ _
  have qNat : q.machine.nm = p.machine.nm := by rw [enter]
  have qReal : q.machine.rm = p.machine.rm := by rw [enter]
  have qSlot := (qReg 1 (by decide)).trans pSlot
  have qBits := (qReg 2 (by decide)).trans pBits
  have qFloor := (qReg 56 (by decide)).trans pFloor
  have qMeta : q.machine.nr 57 = s.machine.nr 57 :=
    (qReg 57 (by decide)).trans (controls 57 (by decide))
  have qLive : q.machine.halted = false := by rw [enter]; exact pLive
  have qRunning : q.done = false := by rw [enter]; exact pRunning
  have qStatus : q = {s with machine := q.machine,work := s.work+(k+2)} := by
    rw [enter,pStatus]; simp [Nat.add_assoc]
  have whole : run^[k+2] s = q := by
    rw [Nat.add_comm,Function.iterate_add_apply]
  have wholeHistory : (run^[k+2] s).history.2.2 = s.history.2.2 := by
    rw [whole]
    have same := congrArg (fun z : InteractionState => z.history.2.2) qStatus
    exact same
  have qRouted : step^[k+2] (s,tapes) = (q,tapes) := by
    rw [← whole]
    exact schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω (k+2) wholeHistory
  have qParked : StoredChild regs q.machine (activeChildState s.machine childPC) :=
    parked.same_banks (qReg 1 (by decide)) (qReg 2 (by decide)) (qReg 56 (by decide)) qNat qReal
  have held : StoredChild regs (atContext q.machine 1) (activeChildState s.machine childPC) := by
    have active : q.machine.nr 1 = 1 := qSlot.trans slot
    have context : atContext q.machine 1 = q.machine := by
      change {q.machine with nr := Function.update q.machine.nr 1 1} = q.machine
      have registers : Function.update q.machine.nr 1 1 = q.machine.nr := by
        calc
          _ = Function.update q.machine.nr 1 (q.machine.nr 1) := congrArg _ active.symm
          _ = _ := Function.update_eq_self _ _
      rw [registers]
    rwa [context]
  have qEmpty : SchedulerEmptyLedger q.machine := by
    have below : 0 < s.machine.nr 56 := by omega
    constructor
    · rw [qNat]; exact (low 0 below (Or.inl metadataPositive)).1.trans empty.count
    · intro i excluded
      rw [qNat,qFloor,qBits,width]
      exact (coord i (by rw [slot]; decide) excluded).1.trans (by rw [← width]; exact empty.bank i excluded)
    · rw [qReg 59 (by decide)]
      exact (controls 59 (by decide)).trans empty.allocation
    · intro ctx fits child i
      rw [qBits] at fits
      rw [qNat,qReal,qFloor,qBits,width]
      have room : ctx < 2^s.machine.nr 2 := fits
      have before := empty.fresh ctx room child i
      rw [width] at before
      have after := images ctx (by rwa [← width]) (by rw [slot]; omega) (by omega) i
      exact ⟨after.1.trans before.1,after.2.trans before.2⟩
  have qRows : readOutput (activeChildState q.machine childPC) = rows := by
    exact qParked.readOutput.trans rowsAt
  have count : frameRecordCount edits = rows.length := denseBoundary_pieceEditRecords_sum_of_decode decoded
  have cursor : SchedulerFrameCursor normalizePre.length childPC bits 1 floor rows edits q := by
    refine ⟨by rw [enter],qLive,qRunning,qRows,qSlot.trans slot,qBits.trans width,qFloor.trans offset,
      (qReg 12 (by decide)).trans pStride,
      ?_,?_,⟨rows.length,by simpa [count] using decoded⟩⟩
    · rw [qReg 60 (by decide),count,pCount,rowsAt]
    · rw [qReg 28 (by decide),pCursor]
      simp only [physicalChildCell,qSlot,qBits,qFloor,count,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
  obtain ⟨norm,cost,ready,status,unread,tag,saved,fresh,unchanged,normalizeWindow,protectedRegisters,normalStrength⟩ :=
    schedulerInitialReport_routed normalizePre normalizePost replay childPC bits floor slots n m T ε G rows
      S ω edits final q tapes cursor decoded valid qEmpty space
  rw [← normalizer] at ready status unread tag saved fresh unchanged normalizeWindow protectedRegisters normalStrength
  refine ⟨k,norm,rfl,cost,?_⟩
  dsimp only
  rw [Function.iterate_add_apply step norm (k+2),qRouted]
  change (step^[norm] (q,tapes)).1 = _ at status
  have address : metadataHead (atContext q.machine 1) = metadataHead s.machine := by
    simp [metadataHead,atContext,qMeta,slot]
  refine ⟨held,ready,saved,by rw [status,qStatus]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm],
    unread,tag,fresh,unchanged,qFloor,qMeta,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [address,qNat]
    exact descriptor j
  · intro i inside above
    rw [address] at above
    rw [qNat,qReal]
    exact low i inside (.inr above)
  · have length := congrArg List.length qRows
    simpa [readOutput,activeChildState,contextBankView,cursor.slot,cursor.width,cursor.offset] using length
  · intro r member
    have normalizerKeeps : r ∈ ([38,41,57,58,61] : List ℕ) := by
      simp only [List.mem_cons,List.mem_singleton] at member ⊢
      tauto
    have callbackKeeps : r ∈ ([38,41,57,58,59,63] : List ℕ) := by
      simp only [List.mem_cons,List.mem_singleton] at member ⊢
      tauto
    have gateKeeps : q.machine.nr r = p.machine.nr r := by
      have different : r ≠ 8 := by
        simp at member
        rcases member with rfl | rfl | rfl | rfl <;> decide
      exact qReg r different
    exact (protectedRegisters r normalizerKeeps).trans (gateKeeps.trans (controls r callbackKeeps))
  · exact (protectedRegisters 61 (by decide)).trans ((qReg 61 (by decide)).trans pRootStride)
  · intro i hi
    rw [Function.iterate_add_apply step i (k+2),qRouted]
    exact normalizeWindow i hi
  · have within : s.machine.nr 57 < floor := by
      unfold metadataHead at metadata
      omega
    have before : s.machine.nr 57 < metadataHead s.machine := by
      unfold metadataHead
      omega
    have normalizerMeta : (step^[norm] (q,tapes)).1.machine.nr 57 = q.machine.nr 57 :=
      protectedRegisters 57 (by decide)
    have normalizerReal : (step^[norm] (q,tapes)).1.machine.rm (s.machine.nr 57) =
        q.machine.rm (s.machine.nr 57) := (unchanged _ within).2
    rw [normalizerMeta,qMeta,normalizerReal,qReal]
    exact (low _ (by rwa [offset]) (.inl before)).2
  · intro forbidden outsideCallback outsideGate i before
    let callbackCode := schedulerDecompositionCallback callbackPre.length gatePre.length regs
    let gateCode : OnlineProgram := [.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length replay)]
    have ranges (j : ℕ) (inside : j < k+2) :
        let pc := (run^[j] s).machine.pc
        (callbackPre.length ≤ pc ∧ pc < callbackPre.length+callbackCode.length) ∨
        (gatePre.length ≤ pc ∧ pc < gatePre.length+gateCode.length) := by
      by_cases inCallback : j < k
      · let padding : OnlineProgram := List.replicate callbackPre.length (.core .halt)
        have length : padding.length = callbackPre.length := by simp [padding]
        have short := schedulerDecompositionCallback_ready padding [] regs gatePre.length childPC n m T
          ε G S ω s (pc.trans length.symm) live running widthFits supported (by rwa [offset])
        dsimp only at short
        rw [length,width,List.append_nil] at short
        obtain ⟨shortStatus,_,shortLive,_⟩ := short
        have shortRunning := (congrArg InteractionState.done shortStatus).trans running
        have range := (bernsteinGuardedBlock_transfer callbackPre callbackCode callbackPost
          n m T ε G S ω s k shortRunning shortLive).2 j inCallback
        rw [← callback] at range
        exact Or.inl range
      · let padding : OnlineProgram := List.replicate gatePre.length (.core .halt)
        have length : padding.length = gatePre.length := by simp [padding]
        have short := schedulerInitialGate_online (padding++gateCode) padding [] 0 normalizePre.length replay
          n m T ε G S ω p (by simp [gateCode]) (pPC.trans length.symm) pLive pRunning
        have shortRunning : ((onlineStep (padding++gateCode) n m 0 T ε G false S ω)^[2] p).done = false := by
          rw [short]; exact pRunning
        have shortLive : ((onlineStep (padding++gateCode) n m 0 T ε G false S ω)^[2] p).machine.halted = false := by
          rw [short]; exact pLive
        have range := (bernsteinGuardedBlock_transfer gatePre gateCode gatePost n m T ε G S ω p 2
          shortRunning shortLive).2 (j-k) (by omega)
        change P = gatePre++gateCode++gatePost at gate
        rw [← gate] at range
        dsimp only
        rw [show j = j-k+k by omega,Function.iterate_add_apply]
        exact Or.inr range
    have sameSlot := schedulerRun_window_preserves_slot (P := P) (ticks := k+2) (q := s)
      (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω) (by
        intro j bound
        rcases ranges j bound with ⟨lo,hi⟩ | ⟨lo,hi⟩
        · exact schedulerBlock_slot_instruction callback
            (schedulerDecompositionCallback_keeps_slot _ _ _) lo hi
        · apply schedulerBlock_slot_instruction (block := gateCode) gate _ lo hi
          intro inst member
          simp [gateCode] at member
          rcases member with rfl|rfl <;> exact ⟨_,rfl,by intro equal; cases equal⟩)
    have prefixHistory := bernstein_no_draw_prefix P n m T ε G S ω s wholeHistory i before.le
    have routed : step^[i] (s,tapes) = (run^[i] s,tapes) :=
      schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω i prefixHistory
    change (step^[i] (s,tapes)).1.machine.pc ≠ forbidden ∧
      (step^[i] (s,tapes)).1 ∉ schedulerDrawStates P ∧
      (step^[i] (s,tapes)).1.machine.nr 1 = s.machine.nr 1 ∧ _
    rw [routed]
    refine ⟨?_, noDraw_of_equal_count P n m 0 T ε G false S ω s (k+2)
      (congrArg List.length wholeHistory) i before,sameSlot i before.le,?_⟩
    · intro hit
      change (run^[i] s).machine.pc = forbidden at hit
      rcases ranges i before with ⟨lo,hi⟩ | ⟨lo,hi⟩
      · dsimp only [callbackCode] at hi
        rw [hit] at lo hi
        rcases outsideCallback with earlier | later <;> omega
      · dsimp only [gateCode,List.length_cons,List.length_nil] at hi
        rw [hit] at lo hi
        rcases outsideGate with earlier | later <;> omega
    · intro pastGate pastNormalize pastReplay elapsed
      have scope (j : ℕ) (bound : j < k+2) :
          ∃ op : ArithmeticInstruction, P[(run^[j] s).machine.pc]? = some (.core op) ∧
            callbackPre.length ≤ (run^[j] s).machine.pc ∧
            SchedulerTargetsAtLeast (callbackPre.length+1) (.core op) := by
        rcases ranges j bound with ⟨lo,hi⟩ | ⟨lo,hi⟩
        · have all (inst : OnlineInstruction) (member : inst ∈ callbackCode) :
              ∃ op : ArithmeticInstruction, inst = .core op ∧
                SchedulerTargetsAtLeast (callbackPre.length+1) (.core op) := by
            obtain ⟨op,eq,_⟩ := schedulerDecompositionCallback_keeps_slot _ _ _ inst member
            refine ⟨op,eq,?_⟩
            rw [← eq]
            exact schedulerDecompositionCallback_targets_after_entry _ _ _ pastGate inst member
          obtain ⟨op,fetch,targets⟩ := schedulerBlock_instruction callback all lo hi
          exact ⟨op,fetch,lo,targets⟩
        · have all (inst : OnlineInstruction) (member : inst ∈ gateCode) :
              ∃ op : ArithmeticInstruction, inst = .core op ∧
                SchedulerTargetsAtLeast (callbackPre.length+1) (.core op) := by
            simp [gateCode] at member
            rcases member with rfl|rfl <;> exact ⟨_,rfl,by simp [SchedulerTargetsAtLeast] <;> omega⟩
          obtain ⟨op,fetch,targets⟩ := schedulerBlock_instruction gate all lo hi
          exact ⟨op,fetch,pastGate.le.trans lo,targets⟩
      have liveEnd : (run^[k+2] s).machine.halted = false := by
        rw [whole]
        exact qLive
      have runningEnd : (run^[k+2] s).done = false := by
        rw [whole]
        exact qRunning
      exact schedulerRun_window_past_entry scope runningEnd liveEnd i elapsed before.le
  · have qStrength : q.machine.rr 62 = s.machine.rr 62 := by
      rw [enter]
      exact pStrength
    exact normalStrength.trans qStrength

private theorem bernsteinFirstReplay_start {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {entry childPC bits floor slots limit strength maxBirth rawRows : ℕ}
    {η : ℝ} {B : ResourceBounds} {regs : List (Bool × ℕ)} {pieces : List PieceBatch}
    {s : InteractionState} {origin : ArithmeticState} {tapes : Fin (slots+1) → BucketTape}
    (ready : SchedulerInitialReplayInput entry childPC bits floor pieces s)
    (saved : SchedulerSavedInitialReport origin s.machine)
    (space : 2 ≤ limit) (reserved : limit ≤ 2^bits-2-rawRows)
    (empty : ∀ ctx < 2^bits-2-rawRows, 2 ≤ ctx → ∀ i,
      contextBankView s.machine.nm floor bits ctx i = 0 ∧ contextBankView s.machine.rm floor bits ctx i = 0) :
    let rows := readOutput (activeChildState s.machine childPC)
    let edits := initialSamplerEdits pieces
    ∃ scan : SchedulerPassInvariant regs entry childPC bits 1 floor rows
        ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits s,
      BernsteinReplayMemory true limit origin s.machine ∧
      BernsteinSamplerArchive strength maxBirth slots B η scan.pieces tapes authority := by
  obtain ⟨scan⟩ := ready.start (by omega) regs
  refine ⟨scan,⟨saved.sameWidth,saved.sameFloor,?_,?_,saved,?_⟩,?_⟩
  · rw [ready.width]
    omega
  · rw [ready.unallocated]
    exact ⟨le_rfl,space⟩
  · intro ctx inside unallocated i
    rw [ready.width,ready.offset]
    exact empty ctx (inside.trans_le reserved) (by rwa [ready.unallocated] at unallocated) i
  · intro b belongs
    simp at belongs

private theorem bernsteinFirstReplay_valid (pieces : List PieceBatch)
    (unique : (pieces.map fun b => b.start.key).Nodup) :
    applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint) := by
  change applyPieceEdits (([] : List PieceBatch).map PieceBatch.checkpoint) (initialSamplerEdits pieces) = _
  apply apply_initial_births (initialSamplerEdits pieces) [] (initialSamplerEdits_onlyBirths pieces)
  rw [initialSamplerEdits_fold,List.map_map]
  simpa only [Function.comp_def,PieceBatch.initialSampler,initialPieceBatch,newPiece,
    PieceBatch.initialReplay_checkpoint_key] using unique

private theorem bernsteinReplay_geometry {regs : List (Bool × ℕ)}
    {entry childPC bits floor limit maxBirth strength slots : ℕ} {rows : Graph} {scan : FrameScanState}
    {edits : List PieceEdit} {q : InteractionState} {first : Bool} {origin : ArithmeticState}
    {B : ResourceBounds} {η : ℝ} {unread : Fin (slots+1) → BucketTape}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan edits q)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory first limit origin q.machine)
    (offset : floor = 32*2^bits) (metadata : q.machine.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits) :
    3*q.machine.nm 0 < floor ∧
    (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor) ∧
    (∀ b ∈ scan.batches, metadataHead (atContext q.machine (ready.pieces.slot b.start.key))+9 ≤ floor) := by
  have rowBound := ready.pieces.rows_bound limit maxBirth memory.allocation.2 archive.output_rows
  have size := ready.pieces.ledger.count_le limit maxBirth rowBound
  have geometry (j : ℕ) (room : j < 2^bits) :
      3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor := by
    rw [metadata,offset]
    omega
  refine ⟨by rw [offset]; omega,geometry,?_⟩
  intro b member
  have room := (ready.pieces.allocated b member).2.trans_le ready.pieces.nextFits
  rw [ready.cursor.width] at room
  simpa [metadataHead,atContext] using (geometry _ room).2

private theorem bernsteinReplay_cursor_admin
    {base seen later : ℕ} {s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t) (bound : s.nr 58 ≤ base+4*seen) (consumed : seen ≤ later) :
    t.nr 58 ≤ base+4*later := by
  rw [frame.inputCursor]
  omega

private theorem bernsteinReplay_cursor_birth
    {base seen lower upper slot key : ℕ} {parents : List ℕ} {edges : Graph} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t (childInputCells parents.length edges.length))
    (bound : s.nr 58 ≤ base+4*seen) :
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.create key parents edges)) := by
  rw [frame.base]
  simp only [childInputCells,pieceEditRecords]
  omega

private theorem bernsteinReplay_cursor_erase
    {base seen lower upper slot key id : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t)
    (bound : s.nr 58 ≤ base+4*seen) : t.nr 58 ≤ base+4*(seen+pieceEditRecords (.eraseEdge key id)) := by
  rw [frame.base,Nat.add_zero]
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

private theorem initialSamplerEdits_creates (batches : List PieceBatch) :
    ∀ edit ∈ initialSamplerEdits batches, edit.creates = true := by
  intro edit member
  obtain ⟨batch,_,rfl⟩ := List.mem_map.mp member
  rfl

private theorem initialSamplerEdits_records_le (edits : List PieceEdit) (batches : List PieceBatch) :
    frameRecordCount (initialSamplerEdits (edits.foldl advancePieceBatches batches)) ≤
      frameRecordCount (initialSamplerEdits batches)+frameRecordCount edits := by
  have step (batches : List PieceBatch) (edit : PieceEdit) :
      frameRecordCount (initialSamplerEdits (advancePieceBatches batches edit)) ≤
        frameRecordCount (initialSamplerEdits batches)+pieceEditRecords edit := by
    cases edit with
    | remove key =>
      induction batches with
      | nil => simp [advancePieceBatches,initialSamplerEdits,frameRecordCount]
      | cons batch rest ih =>
        by_cases atKey : batch.start.key = key <;>
          simp [advancePieceBatches,initialSamplerEdits,frameRecordCount,atKey] at ih ⊢ <;> omega
    | eraseEdge key id =>
      have stronger : frameRecordCount (initialSamplerEdits (advancePieceBatches batches (.eraseEdge key id))) ≤
          frameRecordCount (initialSamplerEdits batches) := by
        induction batches with
        | nil => simp [advancePieceBatches,initialSamplerEdits,frameRecordCount]
        | cons batch rest ih =>
          have shrink : ({batch with erasedRev := id::batch.erasedRev} : PieceBatch).checkpoint.live.length ≤
              batch.checkpoint.live.length := by
            simpa [PieceBatch.checkpoint,eraseFromPiece] using List.length_filter_le
              (fun e : Edge => e.id != id) batch.checkpoint.live
          have sameParent : ({batch with erasedRev := id::batch.erasedRev} : PieceBatch).checkpoint.parent =
              batch.checkpoint.parent := rfl
          by_cases atKey : batch.start.key = key <;>
            simp [advancePieceBatches,initialSamplerEdits,frameRecordCount,pieceEditRecords,atKey,sameParent] at ih ⊢ <;> omega
      exact stronger.trans (Nat.le_add_right _ _)
    | create key parents edges =>
      simp [advancePieceBatches,initialSamplerEdits,frameRecordCount,pieceEditRecords,initialPieceBatch,
        newPiece,PieceBatch.checkpoint,List.map_append,List.sum_append,Nat.add_comm]
  induction edits generalizing batches with
  | nil => simp [frameRecordCount]
  | cons edit rest ih =>
    have advance := ih (advancePieceBatches batches edit)
    simp only [List.foldl_cons,frameRecordCount,List.map_cons,List.sum_cons] at advance ⊢
    have paid := step batches edit
    unfold frameRecordCount at paid
    omega

end AdaptiveRefresh.Main.Reduction


open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private registerStorePrelude from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private frameAddressSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameStrideSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameCursorFinish from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private metadataTransfers from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
theorem solution :
  (∀ {buffer s t : ArithmeticState}
    (floor : t.nr 56 = s.nr 56) (metadata : t.nr 57 = s.nr 57)
    (unchanged : ∀ i,
      (metadataHead (atContext s 1) ≤ i ∧ i < metadataHead (atContext s 1)+9) ∨
        (∃ j, 17 ≤ j ∧ j ≤ 20 ∧ buffer.nr j ≤ i ∧ i < buffer.nr j+buffer.nr (j+4)) →
      t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {P : OnlineProgram} {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {q : InteractionState}
    (scope : ∀ i < ticks,
      ∃ op : ArithmeticInstruction,
        P[((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc]? = some (.core op) ∧
        destination (.core op) ≠ some (false,1)),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.nr 1 = q.machine.nr 1) ∧
  (∀ {P : OnlineProgram} {base n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {s : InteractionState}
    (scope : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      ∃ op : ArithmeticInstruction, P[q.machine.pc]? = some (.core op) ∧ base ≤ q.machine.pc ∧
        SchedulerTargetsAtLeast (base+1) (.core op))
    (running : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.halted = false),
    ∀ i, 0 < i → i ≤ ticks → base < ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ)),
    ∀ inst ∈ schedulerDecompositionCallback base dispatch regs, ∃ op : ArithmeticInstruction,
      inst = .core op ∧ destination (.core op) ≠ some (false,1)) ∧
  (∀ {P pre post : OnlineProgram} {targets : List ℕ} {n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre++(resumeDispatchCode pre.length targets).map OnlineInstruction.core++post)
    (inside : ∀ i < ticks,
      let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc
      pre.length ≤ pc ∧ pc < pre.length+(resumeDispatchCode pre.length targets).length),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.nr 1 = s.machine.nr 1) ∧
  (∀ (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (replay childPC bits floor slots n m T : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (edits : List PieceEdit) (final : List ExpanderPiece)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length replay)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length replay).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor)
    (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (rowsAt : readOutput (activeChildState s.machine childPC) = rows)
    (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits [] edits = some final) (space : rows.length+4 ≤ 2^bits)
    (firstTag : s.machine.nr 63 = 0),
    let step := bernsteinRoutedStep slots P n m T ε G S
    ∃ callbackTicks normalizeTicks,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7 ∧
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
      SchedulerInitialReplayInput replay childPC bits floor (edits.foldl advancePieceBatches []) t.1 ∧
      SchedulerSavedInitialReport origin.machine t.1.machine ∧
      t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
      t.2 = tapes ∧ t.1.machine.nr 63 = 1 ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.1.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.1.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
      origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
      (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
        s.machine.nr (childMetadataRegisters[j.val]'(j.isLt.trans_le (by decide : 9 ≤ childMetadataRegisters.length)))) ∧
      (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
        origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
      origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = rows.length ∧
      (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
      t.1.machine.nr 61 = 2*2^bits ∧
      (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
        normalizePre.length ≤ v.machine.pc ∧
        v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length replay).length) ∧
      t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
      (∀ forbidden,
        (forbidden < callbackPre.length ∨
          callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
        (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
        ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
        v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
        (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
          callbackPre.length < replay → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {entry childPC bits floor slots limit strength maxBirth rawRows : ℕ}
    {η : ℝ} {B : ResourceBounds} {regs : List (Bool × ℕ)} {pieces : List PieceBatch}
    {s : InteractionState} {origin : ArithmeticState} {tapes : Fin (slots+1) → BucketTape}
    (ready : SchedulerInitialReplayInput entry childPC bits floor pieces s)
    (saved : SchedulerSavedInitialReport origin s.machine)
    (space : 2 ≤ limit) (reserved : limit ≤ 2^bits-2-rawRows)
    (empty : ∀ ctx < 2^bits-2-rawRows, 2 ≤ ctx → ∀ i,
      contextBankView s.machine.nm floor bits ctx i = 0 ∧ contextBankView s.machine.rm floor bits ctx i = 0),
    let rows := readOutput (activeChildState s.machine childPC)
    let edits := initialSamplerEdits pieces
    ∃ scan : SchedulerPassInvariant regs entry childPC bits 1 floor rows
        ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits s,
      BernsteinReplayMemory true limit origin s.machine ∧
      BernsteinSamplerArchive strength maxBirth slots B η scan.pieces tapes authority) ∧
  (∀ (pieces : List PieceBatch)
    (unique : (pieces.map fun b => b.start.key).Nodup),
    applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint)) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    frameRecordCount (initialSamplerEdits (edits.foldl advancePieceBatches batches)) ≤
      frameRecordCount (initialSamplerEdits batches)+frameRecordCount edits) ∧
  (∀ {regs : List (Bool × ℕ)}
    {entry childPC bits floor limit maxBirth strength slots : ℕ} {rows : Graph} {scan : FrameScanState}
    {edits : List PieceEdit} {q : InteractionState} {first : Bool} {origin : ArithmeticState}
    {B : ResourceBounds} {η : ℝ} {unread : Fin (slots+1) → BucketTape}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan edits q)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory first limit origin q.machine)
    (offset : floor = 32*2^bits) (metadata : q.machine.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits),
    3*q.machine.nm 0 < floor ∧
    (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor) ∧
    (∀ b ∈ scan.batches, metadataHead (atContext q.machine (ready.pieces.slot b.start.key))+9 ≤ floor)) ∧
  (∀ {base seen later : ℕ} {s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t) (bound : s.nr 58 ≤ base+4*seen) (consumed : seen ≤ later),
    t.nr 58 ≤ base+4*later) ∧
  (∀ {base seen lower upper slot key : ℕ} {parents : List ℕ} {edges : Graph} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t (childInputCells parents.length edges.length))
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.create key parents edges))) ∧
  (∀ {base seen lower upper slot key id : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t)
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.eraseEdge key id))) :=
  ⟨@BernsteinRootBufferFrame.of_arrays,
    @schedulerRun_window_preserves_slot,
    @schedulerRun_window_past_entry,
    @schedulerDecompositionCallback_keeps_slot,
    @schedulerResumeDispatch_window_slot,
    @bernsteinFirstReport_normalize,
    @bernsteinFirstReplay_start,
    @bernsteinFirstReplay_valid,
    @initialSamplerEdits_records_le,
    @bernsteinReplay_geometry,
    @bernsteinReplay_cursor_admin,
    @bernsteinReplay_cursor_birth,
    @bernsteinReplay_cursor_erase⟩

#print axioms solution
