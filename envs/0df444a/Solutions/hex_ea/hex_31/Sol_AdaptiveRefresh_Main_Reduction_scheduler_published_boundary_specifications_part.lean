-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_published_boundary_specifications_part
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T15:30:15.802474+00:00
-- url     : https://prove2.me/submissions/8a444066-903b-422c-ade3-0ce00bb676ce

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
import Theorems.hex_c6.hex_fc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_replay_entry_specifications_part
import Theorems.hex_10.hex_f2.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_driver_specifications_part
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_84.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_placement
import Theorems.hex_aa.hex_3a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_layout_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_f3.hex_31.Thm_AdaptiveRefresh_Main_Reduction_scheduler_public_update_specifications
import Theorems.hex_65.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_cost_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

set_option linter.defProp false in
private abbrev BernsteinRootBufferFrame.of_arrays := @scheduler_initial_replay_entry_specifications_part.1

set_option linter.defProp false in
private abbrev bernstein59_dense_of_installed_execution := @scheduler_dense_driver_specifications_part.2.2.2

set_option linter.defProp false in
private abbrev scheduler_publish_checkpoint_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_invariant_specifications := @scheduler_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_archive_specifications := @scheduler_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_certified_publication_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_publication_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_public_checkpoint_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSourceYield.first_unit := @scheduler_public_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev publicCheckpoint_scheduler_frame_administrative_charge := @scheduler_cost_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublishReady.publish_state := @scheduler_publish_checkpoint_specifications.2.2.2

set_option linter.defProp false in
private abbrev BernsteinReplayMemory.after_restoration := @scheduler_replay_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.forget_authority := @scheduler_sampler_archive_specifications.1

set_option linter.defProp false in
private abbrev BernsteinPublishReady.publish := @scheduler_certified_publication_specifications.2

set_option linter.defProp false in
private abbrev bernsteinReplay_publishReady := @scheduler_replay_publication_specifications.2.2.2

set_option linter.defProp false in
private abbrev StoredChild.preserve_bank := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ChildInputArrays.preserve_cells := @scheduler_child_input_specifications.{0, 0}.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerPublic_branch := @scheduler_public_update_specifications.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_coordinator_blocks := @scheduler_initialized_layout_specifications.1

theorem BernsteinRootBufferFrame.trans {buffer s q t : ArithmeticState}
    (first : BernsteinRootBufferFrame buffer s q) (last : BernsteinRootBufferFrame buffer q t) :
    BernsteinRootBufferFrame buffer s t := by
  refine ⟨last.floor.trans first.floor,last.metadata.trans first.metadata,?_,?_⟩
  · intro j
    have same : metadataHead (atContext q 1) = metadataHead (atContext s 1) := by
      simp [metadataHead,atContext,first.metadata]
    have equality := last.descriptor j
    rw [same] at equality
    exact equality.trans (first.descriptor j)
  · intro j lo hi i start stop
    obtain ⟨leftNat,leftReal⟩ := first.input j lo hi i start stop
    obtain ⟨rightNat,rightReal⟩ := last.input j lo hi i start stop
    exact ⟨rightNat.trans leftNat,rightReal.trans leftReal⟩

theorem BernsteinRootBufferFrame.after_restore {buffer s t : ArithmeticState}
    (frame : SchedulerRootRestoreFrame s t) (descriptorRoom : metadataHead (atContext s 1)+9 ≤ s.nr 56)
    (inputRoom : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ s.nr 56) :
    BernsteinRootBufferFrame buffer s t := by
  apply BernsteinRootBufferFrame.of_arrays frame.floor frame.metadata
  rintro i (⟨_,inside⟩ | ⟨j,lo,hi,_,inside⟩)
  · exact frame.arrays i (inside.trans_le descriptorRoom)
  · exact frame.arrays i (inside.trans_le (inputRoom j lo hi))

private def BernsteinRootBuffers.publication_rebase
    {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s t root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root)
    (floor : t.nr 56 = s.nr 56)
    (parked : StoredChild regs (atContext t 1) root)
    (preserved : ∀ j : Fin 9, t.nm (metadataHead (atContext t 1)+j.val) =
      s.nm (metadataHead (atContext s 1)+j.val))
    (input : ChildInputArrays {saved.buffer with nm := t.nm,rm := t.rm} n m φ G saved.oldMessage) :
    BernsteinRootBuffers decomposer entry regs n m φ G t root where
  buffer := {saved.buffer with nm := t.nm,rm := t.rm}
  oldMessage := saved.oldMessage
  parked := parked
  input := input
  nativePC := saved.nativePC
  naturalBank := rfl
  realBank := rfl
  floor := saved.floor.trans floor.symm
  descriptor := fun j => (preserved j).trans (saved.descriptor j)
  arraysNat := saved.arraysNat
  arraysReal := saved.arraysReal
  updateNat := saved.updateNat
  updateReal := saved.updateReal

private def BernsteinRootBuffers.after_buffer_frame
    {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s t root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root)
    (frame : BernsteinRootBufferFrame saved.buffer s t)
    (parked : StoredChild regs (atContext t 1) root) :
    BernsteinRootBuffers decomposer entry regs n m φ G t root := by
  apply saved.publication_rebase frame.floor parked
  · intro j
    have same : metadataHead (atContext t 1) = metadataHead (atContext s 1) := by
      simp [metadataHead,atContext,frame.metadata]
    rw [same]
    exact frame.descriptor j
  · apply saved.input.preserve_cells
    · intro _ _
      rfl
    · rfl
    · intro j lo hi i start stop
      exact (frame.input j lo hi i start stop).1.trans (congrFun saved.naturalBank i).symm
    · intro j lo hi i start stop
      exact (frame.input j lo hi i start stop).2.trans (congrFun saved.realBank i).symm

private def BernsteinPublicCheckpoint.first
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first nativeFirst : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (publication : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      first s unread authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape publication.root publication.pieces)
    (nativeOutput : publication.root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G)
    (work : s.work = first.work)
    (reached : ∃ time, (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread))
    (memory : BernsteinReplayMemory false limit s.machine s.machine) (initialized : s.machine.nr 63 = 2)
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length) :
    BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first first s unread authority where
  publication := publication
  source := source
  nativeUnit := publication.rootYield.first_unit initialGraphUnit (by simp [nativeOutput])
  nativeFirst := nativeFirst
  nativeHead := by simp [nativeOutput]
  reached := reached
  memory := memory
  initialized := initialized
  firstWork_le := work.symm.le
  allocations := by simpa [nativeOutput] using allocated
  charge := by
    let zero := SchedulerPrefixCharge.after_first_frame rootRate adminRate birthRate eraseRate (s.machine.nr 59-2)
    exact ⟨0,0,zero.accounts,zero.records.trans (Nat.zero_le _),zero.samplers,Nat.zero_le _,Nat.zero_le _,
      by rw [work,Nat.sub_self]; exact Nat.zero_le _⟩
  accountSlots := by
    simp only [List.length_replicate,SchedulerPrefixCharge.after_first_frame]
    have enough := memory.allocation.1
    omega

private def bernsteinUpdate_work_charge
    {rootRate birthRate eraseRate bits rawBefore sourceBefore framesBefore workBefore : ℕ}
    {report editCount retired nativeTicks rootTicks scanTicks childTicks spent nextSlot : ℕ}
    (previous : SchedulerPrefixCharge rootRate (256*(bits+1)) birthRate eraseRate rawBefore sourceBefore framesBefore workBefore)
    (samplers : SchedulerFrameAccounts birthRate eraseRate
      (previous.accounts.map ChildWorkAccount.records).sum (previous.accounts.map ChildWorkAccount.work).sum
      report childTicks nextSlot)
    (positiveBits : 0 < bits) (edits : editCount ≤ report) (retirement : retired ≤ report+1)
    (native : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25))
    (work : spent ≤ rootTicks+(scanTicks+9)+childTicks) :
    SchedulerPrefixCharge rootRate (256*(bits+1)) birthRate eraseRate (rawBefore+report)
      (sourceBefore+nativeTicks) (framesBefore+1) (workBefore+spent) := by
  have administrative := publicCheckpoint_scheduler_frame_administrative_charge edits retirement scans
    (total := scanTicks+9) le_rfl
  have rate : 36*bits+267 ≤ 256*(bits+1) := by omega
  exact previous.frame_from_sampler_charge samplers.charge native
    (administrative.trans (Nat.mul_le_mul_right (report+1) rate)) work

private def BernsteinPublicCheckpoint.advance_accounted
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate birthRate eraseRate bits duration : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread future : Fin (slots+1) → BucketTape}
    {first prior current report : Snapshot} {s t : InteractionState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior s unread authority)
    (published : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      current t future authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape published.root published.pieces)
    (unit : ∀ i ≤ published.rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (nativeOutput : published.root.outputs = old.publication.root.outputs++[report])
    (outerOutput : t.outputs = s.outputs++[current])
    (execution : (bernsteinRoutedStep slots P n m T ε G S)^[duration] (s,unread) = (t,future))
    (memory : BernsteinReplayMemory false limit t.machine t.machine) (initialized : t.machine.nr 63 = 2)
    (allocated : t.machine.nr 59 ≤ s.machine.nr 59+report.H.length)
    {editCount retired nativeTicks rootTicks scanTicks childTicks spent : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum report.H.length childTicks (t.machine.nr 59))
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : published.root.work = old.publication.root.work+nativeTicks) (outerWork : t.work = s.work+spent)
    (bitPositive : 0 < bits) (edits : editCount ≤ report.H.length) (retire : retired ≤ report.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25))
    (work : spent ≤ rootTicks+(scanTicks+9)+childTicks) :
    BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first current t future authority := by
  have originOutput : old.publication.root.outputs ≠ [] := by
    intro empty
    have head := old.nativeHead
    simp [empty] at head
  have reports : ((old.publication.root.outputs.drop 1).map fun frame => frame.H.length).sum+report.H.length =
      ((published.root.outputs.drop 1).map fun frame => frame.H.length).sum := by
    rw [nativeOutput]
    cases priorOutputs : old.publication.root.outputs with
    | nil => exact (originOutput priorOutputs).elim
    | cons head tail => simp [List.map_append,List.sum_append]
  have native : old.publication.root.work-old.nativeFirst.work+nativeTicks = published.root.work-old.nativeFirst.work := by
    rw [nativeWork]
    omega
  have publicCount : s.outputs.length-1+1 = t.outputs.length-1 := by
    have nonempty : 0 < s.outputs.length := by
      rw [← old.publication.rootCount]
      exact List.length_pos_iff_ne_nil.mpr originOutput
    rw [outerOutput,List.length_append,List.length_singleton]
    omega
  have total : s.work-first.work+spent = t.work-first.work := by
    rw [outerWork]
    have firstLe := old.firstWork_le
    omega
  let measured := bernsteinUpdate_work_charge old.charge accounts bitPositive edits retire rootCharge scans work
  let charge := measured.reindex reports native publicCount total
  apply old.advance published source unit nativeOutput execution (by rw [outerWork]; omega) memory initialized allocated charge
  exact accounts.slots

private theorem bernsteinFramePath_of_publications
    (P pre post child : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T resume slots maxBirth : ℕ) (C φ ε A : ℝ) (B samplerBounds : ResourceBounds)
    (G : Graph) (S : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop)
    (startupRun :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∃ ticks,
        let arrived := step^[ticks] (({G := G} : InteractionState),tapes)
        let frame := publicationSnapshot arrived.1
        arrived.1.outputs = [] ∧ (frame.work : ℝ) ≤ initBudget B n m ε ∧
          Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
          carry frame frame (step arrived))
    (unitUpdate :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∀ first prior state, BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
        state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
        ∀ add id u v, state.1.message = forwardedMessage add id u v 1 →
          state.1.outputs.length < T+1 ∧
          ∃ ticks,
            let arrived := step^[ticks] state
            let frame := publicationSnapshot arrived.1
            arrived.1.outputs = state.1.outputs ∧
              (frame.work : ℝ)-first.work ≤ updateBudget B m state.1.outputs.length ε ∧
              Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
              carry first frame (step arrived)) :
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  refine ⟨{ ready := fun first state => ∃ prior, BernsteinAfterPublication pre n m prior state.1 ∧ carry first prior state
            initial := ?_
            advance := ?_ }⟩
  · obtain ⟨ticks,empty,startup,⟨before⟩,check⟩ := startupRun
    obtain ⟨outputs,_,after,assembly,_,_⟩ :=
      before.publish (T := T) (G := G) (S := S) ω layout nonnegative
    refine ⟨ticks+1,_,?_,?_,assembly,startup,zeroBudget⟩
    · rw [Function.iterate_succ_apply']
      simpa only [empty,List.nil_append] using outputs
    · rw [Function.iterate_succ_apply']
      exact ⟨_,after,check⟩
  · intro first state h _
    obtain ⟨prior,after,check⟩ := h
    rcases schedulerPublic_branch P pre post resume slots n m T regs ε G prior.G S ω state.1 state.2
        layout after.pc after.live after.valid after.capacity after.unit after.deliver with terminal|accepted
    · exact Or.inl terminal
    · obtain ⟨running,valid,capacity,unit,add,id,u,v,msg⟩ := accepted
      obtain ⟨room,ticks,same,charge,⟨before⟩,nextCheck⟩ :=
        unitUpdate first prior state after check running valid capacity unit add id u v msg
      obtain ⟨outputs,_,next,assembly,_,_⟩ :=
        before.publish (T := T) (G := G) (S := S) ω layout nonnegative
      refine Or.inr ⟨room,ticks+1,_,?_,?_,assembly,charge⟩
      · rw [Function.iterate_succ_apply']
        simpa only [same] using outputs
      · rw [Function.iterate_succ_apply']
        exact ⟨_,next,nextCheck⟩

/-- The result of consuming a certified report, before the replay
gate and public yield. All child and root images belong to this state. -/

private theorem BernsteinReplayExit.to_publication {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority) :
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 2 ∧
        StoredChild regs (atContext t.1.machine 1) ready.root ∧
        ticks = bernsteinReplayExitTicks s.machine ∧
        SchedulerRootRestoreFrame s.machine t.1.machine ∧
        ∃ next : BernsteinPublishReady publishPre (RAMImplementation.sampledRefreshProgram strength) regs C φ ε A B n m maxBirth t.1,
          next.pieces = ready.pieces ∧ next.samplers = ready.samplers ∧
            BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) next.ledger t.2 authority ∧
            next.ledger.slot = ready.cursor.pieces.slot ∧ next.ledger.paused = ready.cursor.pieces.paused :=
  bernsteinReplay_publishReady P replayPre replayPost gatePre gatePost restorePre restorePost publishPre regs
    erase birth slots n m T maxBirth strength ε C φ A B G S ω s tapes ready.root ready.pieces ready.samplers
    ready.cursor.pieces replay gate restore ready.cursor.cursor.pc ready.cursor.cursor.live ready.cursor.cursor.running
    (by simpa [frameRecordCount] using ready.cursor.cursor.count) ready.rootParked
    ready.widthRoom ready.outputRoom ready.metadataRoom ready.archive ready.related
    ready.valid ready.cap ready.unit ready.decomposition ready.uniformSize

/-- Close one compiled frame, retaining the source buffers for the
next accepted message and the fresh-bank reserve for future births. -/
private theorem BernsteinReplayExit.publish_state {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {tapes : Fin (slots+1) → BucketTape} {first : Bool} {origin : ArithmeticState}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory first limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (oneFrame : root.outputs.length = s.outputs.length+1)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = s.outputs++[frame] ∧ out.1.work = s.work+(ticks+1) ∧ out.1.work = frame.work ∧ out.2 = tapes ∧
      BernsteinAfterPublication publishPre n m frame out.1 ∧ Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      (∃ carried : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
        frame out.1 out.2 authority, carried.root = root ∧ carried.pieces = ready.pieces ∧ carried.samplers = ready.samplers ∧
          carried.rootYield.tick = rootYield.tick ∧ carried.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
          BernsteinLedgerPublicationMatch ready.cursor.pieces carried.ledger) ∧
      BernsteinReplayMemory false limit out.1.machine out.1.machine ∧ out.1.machine.nr 63 = 2 ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine := by
  obtain ⟨extra,status,streams,tag,stored,duration,framed,published,piecesAt,samplersAt,archive,slotsAt,pausedAt⟩ :=
    ready.to_publication ω replay gate restore
  subst extra
  let step := bernsteinRoutedStep slots P n m T ε G S
  let before := step^[bernsteinReplayExitTicks s.machine] (s,tapes)
  have descriptorRoom : metadataHead (atContext s.machine 1)+9 ≤ s.machine.nr 56 := by
    simpa [metadataHead,atContext,prefixFrame.metadata,prefixFrame.floor] using metadata
  have inputRoom : ∀ j, 17 ≤ j → j ≤ 20 → beforeRoot.buffer.nr j+beforeRoot.buffer.nr (j+4) ≤ s.machine.nr 56 := by
    intro j lo hi
    rw [prefixFrame.floor,← beforeRoot.floor]
    exact beforeRoot.input.reserved j lo hi
  have completeFrame := prefixFrame.trans (BernsteinRootBufferFrame.after_restore framed descriptorRoom inputRoom)
  let beforeRoot' := beforeRoot.after_buffer_frame completeFrame (by rwa [hasRoot] at stored)
  have graph := congrArg InteractionState.G status
  have priorOutputs := congrArg InteractionState.outputs status
  obtain ⟨outputs,unread,after,assembly,machine,work⟩ :=
    published.publish (T := T) (G := G) (S := S) (tapes := before.2) ω publish nonnegative
  obtain ⟨carry,reusedRoot,reusedPieces,reusedSamplers,reusedTick,reusedBuffer,reusedSlots,reusedPaused⟩ :=
    published.publish_state ω publish nonnegative beforeRoot' rootYield
    (sameGraph.trans graph.symm) (by rwa [priorOutputs]) archive
  have beforeMem := mem.after_restoration framed
  have afterMem : BernsteinReplayMemory false limit (step before).1.machine (step before).1.machine := by
    rw [machine]
    exact beforeMem.after_restoration ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,
      fun _ _ => rfl,rfl⟩
  have keptRegisters : SchedulerRootRestoreFrame s.machine (step before).1.machine := by
    rw [machine]
    exact ⟨framed.width,framed.floor,framed.metadata,framed.allocation,framed.banks,framed.arrays,
      framed.registers,framed.strength⟩
  have priorWork : before.1.work = s.work+bernsteinReplayExitTicks s.machine := by
    have equality := congrArg InteractionState.work status
    exact equality
  change (step before).1.work = before.1.work+1 at work
  change (step before).1.machine = _ at machine
  change before.1.machine.nr 63 = 2 at tag
  have matched : BernsteinLedgerPublicationMatch ready.cursor.pieces carry.ledger :=
    ⟨reusedSamplers.trans samplersAt,fun b _ =>
      ⟨congrFun (reusedSlots.trans slotsAt) b.start.key,congrFun (reusedPaused.trans pausedAt) b.start.key⟩⟩
  exact ⟨by rwa [priorOutputs] at outputs,by rw [work,priorWork,Nat.add_assoc],
    by simpa [publicationSnapshot] using work,
    unread.trans streams,after,assembly,
    ⟨carry,reusedRoot,reusedPieces.trans piecesAt,reusedSamplers.trans samplersAt,reusedTick,reusedBuffer,matched⟩,
    afterMem,by change (step before).1.machine.nr 63 = 2; rw [machine]; exact tag,
    keptRegisters.allocation,keptRegisters⟩

private theorem BernsteinReplayExit.publish_initial
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory true limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reach : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (({G := G} : InteractionState),full) = (s,tapes)) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ frame.work = s.work+(ticks+1) ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine := by
  have oneFrame : root.outputs.length = s.outputs.length+1 := by simp [rootOutput,empty]
  obtain ⟨outputs,work,frameWork,_,_,_,⟨carried,rootAt,piecesAt,_,_,buffer,matched⟩,memory,initialized,allocation,registers⟩ :=
    ready.publish_state ω replay gate restore publish mem rootYield hasRoot sameGraph oneFrame nonnegative beforeRoot prefixFrame metadata
  let step := bernsteinRoutedStep slots P n m T ε G S
  let ticks := bernsteinReplayExitTicks s.machine
  have reached : step^[ticks+1+elapsed] (({G := G} : InteractionState),full) = step (step^[ticks] (s,tapes)) := by
    rw [Function.iterate_add_apply step (ticks+1) elapsed,reach,Function.iterate_succ_apply']
  have keptSource : BernsteinSourceContinuation decomposer n m T C φ G strategy tape carried.root carried.pieces := by
    rwa [rootAt,piecesAt]
  have keptOutput : carried.root.outputs = [nativeFirst] := by rwa [rootAt]
  exact ⟨by simpa [empty] using outputs,frameWork.symm.trans work,
    ⟨BernsteinPublicCheckpoint.first carried keptSource keptOutput initialGraphUnit frameWork ⟨_,reached⟩ memory initialized
      (by rwa [allocation]),rootAt,buffer,matched,rfl⟩,allocation,registers⟩

private theorem BernsteinReplayExit.publish_update
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate birthRate eraseRate elapsed : ℕ} {ε C φ A : ℝ} {B : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {oldState s root : InteractionState}
    {full oldUnread tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {first prior sourceFrame : Snapshot}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior oldState oldUnread authority)
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory false limit origin s.machine) (tag : s.machine.nr 63 = 2)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (unitPrefix : ∀ i ≤ rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (reported : root.outputs = old.publication.root.outputs++[sourceFrame]) (publicUnchanged : s.outputs = oldState.outputs)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (oldState,oldUnread) = (s,tapes))
    {editCount retired nativeTicks rootTicks scanTicks childTicks : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum sourceFrame.H.length childTicks (s.machine.nr 59))
    (allocated : s.machine.nr 59 ≤ oldState.machine.nr 59+sourceFrame.H.length)
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : root.work = old.publication.root.work+nativeTicks)
    (preWork : oldState.work ≤ s.work)
    (preBudget : s.work ≤ oldState.work+rootTicks+scanTicks+childTicks+2)
    (bitPositive : 0 < bits) (edits : editCount ≤ sourceFrame.H.length) (retire : retired ≤ sourceFrame.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25)) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = oldState.outputs++[frame] ∧
      out.1.work = frame.work ∧ out.1.work = s.work+(ticks+1) ∧ out.1.machine.nr 59 = s.machine.nr 59 ∧
      SchedulerRootRestoreFrame s.machine out.1.machine ∧
      ∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = accounts.charge.accounts := by
  have oneFrame : root.outputs.length = s.outputs.length+1 := by
    rw [reported,List.length_append,List.length_singleton,old.publication.rootCount,publicUnchanged]
  obtain ⟨outputs,work,frameWork,_,_,_,⟨carried,rootAt,piecesAt,_,sourceTick,buffer,matched⟩,memory,initialized,allocation,registers⟩ :=
    ready.publish_state ω replay gate restore publish mem rootYield hasRoot sameGraph oneFrame nonnegative beforeRoot prefixFrame metadata
  let step := bernsteinRoutedStep slots P n m T ε G S
  let ticks := bernsteinReplayExitTicks s.machine
  let out := step (step^[ticks] (s,tapes))
  change out.1.work = s.work+(ticks+1) at work
  change out.1.machine.nr 59 = s.machine.nr 59 at allocation
  have exitCost : ticks = 6 := by simp [ticks,bernsteinReplayExitTicks,tag]
  have run : step^[ticks+1+elapsed] (oldState,oldUnread) = out := by
    rw [Function.iterate_add_apply step (ticks+1) elapsed,reached,Function.iterate_succ_apply']
  have newOutput : out.1.outputs = oldState.outputs++[publicationSnapshot (step^[ticks] (s,tapes)).1] := by
    simpa only [out,publicUnchanged] using outputs
  let spent := out.1.work-oldState.work
  have elapsedWork : out.1.work = oldState.work+spent := by dsimp only [spent]; omega
  have workBudget : spent ≤ rootTicks+(scanTicks+9)+childTicks := by dsimp only [spent]; omega
  have sourceAt : BernsteinSourceContinuation decomposer n m T C φ G strategy tape carried.root carried.pieces := by
    rwa [rootAt,piecesAt]
  have nativeUnit : ∀ i ≤ carried.rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G := by
    simpa only [sourceTick] using unitPrefix
  let nextAccounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum sourceFrame.H.length childTicks (out.1.machine.nr 59) :=
    ⟨accounts.charge,accounts.slots.trans allocation.symm⟩
  refine ⟨newOutput,frameWork,work,allocation,registers,⟨old.advance_accounted carried sourceAt nativeUnit (by rwa [rootAt]) newOutput run memory initialized
    (by rwa [allocation]) nextAccounts nativeBefore (by rwa [rootAt]) elapsedWork bitPositive edits retire rootCharge scans workBudget,
    rootAt,buffer,matched,rfl⟩⟩

/-- Assemble the public execution from finished replays. The
continuation is evaluated at the concrete post-yield state, including
the first restoration and the following strategy response. -/
private theorem bernsteinFramePath_from_replays {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost : OnlineProgram)
    (regs : List (Bool × ℕ)) (erase birth bits floor slots n m T resume maxBirth strength : ℕ)
    (C φ ε A : ℝ) (B samplerBounds : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (tapes : Fin (slots+1) → BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2)) (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop)
    (begin :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∃ ticks childPC, let exit := step^[ticks] (({G := G} : InteractionState),tapes)
        let publishAt := step^[bernsteinReplayExitTicks exit.1.machine] exit
        Nonempty (BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC exit.1 exit.2 authority) ∧
        exit.1.outputs = [] ∧
        ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε ∧
        carry (publicationSnapshot publishAt.1) (publicationSnapshot publishAt.1) (step publishAt))
    (next :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∀ first prior state, BernsteinAfterPublication publishPre n m prior state.1 → carry first prior state →
        state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
        ∀ add id u v, state.1.message = forwardedMessage add id u v 1 → state.1.outputs.length < T+1 ∧
          ∃ ticks childPC, let exit := step^[ticks] state
            let publishAt := step^[bernsteinReplayExitTicks exit.1.machine] exit
            Nonempty (BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC exit.1 exit.2 authority) ∧
            exit.1.outputs = state.1.outputs ∧
            ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ)-first.work ≤
              updateBudget B m state.1.outputs.length ε ∧
            carry first (publicationSnapshot publishAt.1) (step publishAt)) :
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes) := by
  apply bernsteinFramePath_of_publications P publishPre publishPost (RAMImplementation.sampledRefreshProgram strength) regs
    n m T resume slots maxBirth C φ ε A B samplerBounds G S ω tapes publish nonnegative zeroBudget carry
  · obtain ⟨ticks,childPC,⟨exit⟩,outputs,charge,invariant⟩ := begin
    obtain ⟨extra,status,_,_,_,duration,_,ready,_,_,_⟩ := exit.to_publication ω replay gate restore
    rw [← duration] at charge invariant
    refine ⟨extra+ticks,?_⟩
    rw [Function.iterate_add_apply]
    exact ⟨(congrArg InteractionState.outputs status).trans outputs,
      by simpa [publicationSnapshot,congrArg InteractionState.work status] using charge,⟨ready⟩,invariant⟩
  · dsimp only
    intro first prior state previous invariant running valid capacity unit add id u v message
    obtain ⟨room,ticks,childPC,⟨exit⟩,outputs,charge,carryNext⟩ :=
      next first prior state previous invariant running valid capacity unit add id u v message
    obtain ⟨extra,status,_,_,_,duration,_,ready,_,_,_⟩ := exit.to_publication ω replay gate restore
    rw [← duration] at charge carryNext
    refine ⟨room,extra+ticks,?_⟩
    rw [Function.iterate_add_apply]
    exact ⟨(congrArg InteractionState.outputs status).trans outputs,
      by simpa [publicationSnapshot,congrArg InteractionState.work status] using charge,⟨ready⟩,carryNext⟩

set_option maxHeartbeats 1200000 in
private theorem bernsteinInitialized_path_of_replay_exits {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (decomposer : OnlineProgram) (C K samplingK d slots n m T maxBirth strength : ℕ)
    (ε A : ℝ) (B samplerBounds : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (tapes : Fin (slots+1) → BucketTape)
    (nonnegative : 0 ≤ ε*(schedulerConductance K m)^5/(2*(C : ℝ)^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop) :
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := (entry+schedulerBodyLength decomposer)+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child) regs
      schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    let φ := schedulerConductance K m
    let bits := (d+1)*capacityBits m
    let floor := 32*2^bits
    let step := bernsteinRoutedStep slots P n m T ε G S
    (∃ ticks childPC, let exit := step^[ticks] (({G := G} : InteractionState),tapes)
      let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
      Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
        exit.1 exit.2 authority) ∧ exit.1.outputs = [] ∧
      ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε ∧
      carry (publicationSnapshot atYield.1) (publicationSnapshot atYield.1) (step atYield)) →
    (∀ pre : OnlineProgram, pre.length = loc.publish → ∀ first prior state,
      BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
      state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
      ∀ add id u v, state.1.message = forwardedMessage add id u v 1 → state.1.outputs.length < T+1 ∧
        ∃ ticks childPC, let exit := step^[ticks] state
          let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
          Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
            exit.1 exit.2 authority) ∧ exit.1.outputs = state.1.outputs ∧
          ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ)-first.work ≤
            updateBudget B m state.1.outputs.length ε ∧ carry first (publicationSnapshot atYield.1) (step atYield)) →
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes) := by
  dsimp only
  intro begin next
  let child := configurableAdditiveProgram 2000 2001
  let regs := schedulerRegisters decomposer child
  let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
  let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
  let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child) regs
    schedulerRetireHandler schedulerReconcileHandler
  obtain ⟨_,_,_,_,⟨publishPre,publishPost,publishPC,publish⟩,_,_,_,⟨replayPre,replayPost,replayPC,replay⟩⟩ :=
    bernsteinInitializedScheduler_coordinator_blocks C K samplingK d decomposer
  obtain ⟨_,⟨gatePre,gatePost,gatePC,gate⟩,_,⟨restorePre,restorePost,restorePC,restore⟩⟩ :=
    scheduler_initial_report_placement C K samplingK d decomposer
  refine bernsteinFramePath_from_replays (authority := authority) _ replayPre replayPost gatePre gatePost
    restorePre restorePost publishPre publishPost regs loc.erase loc.birth ((d+1)*capacityBits m) (32*2^((d+1)*capacityBits m))
    slots n m T loc.resume maxBirth strength C (schedulerConductance K m) ε A B samplerBounds G S ω tapes
    ?_ ?_ ?_ ?_ nonnegative zeroBudget carry ?_ ?_
  · rwa [replayPC,gatePC]
  · rwa [restorePC,publishPC]
  · rwa [restorePC,publishPC]
  · rwa [publishPC]
  · rwa [replayPC]
  · rw [replayPC]
    exact next publishPre publishPC

private theorem bernstein59_initialized_from_boundaries
    (realize : Bernstein59InstalledBoundaries) : BernsteinInitializedExecution := by
  unfold Bernstein59InstalledBoundaries at realize
  intro h c decomposer C K hc hC hK kappa exponent d confidence
  intro samplingK positiveSampling sizeRate nativeRate sizePositive nativePositive uniform
  intro child entry regs targets coord loc rate B n m T ε G S hn dense ep small valid cap weight unit horizon measurable
  intro slots root φ η A program full clean source children
  have boundary := realize h c decomposer C K hc hC hK samplingK positiveSampling sizeRate nativeRate
    sizePositive nativePositive uniform n m T ε G S hn dense ep small valid cap weight unit horizon measurable
    full clean source children
  let strength := samplingK*(capacityBits (max 2 m))^2
  let samplerBounds := RAMImplementation.sampledTransferBounds strength ((capacityBits (max 2 m) : ℝ)*confidence)
  let maxBirth := (max 2 m)^exponent
  have etaNonnegative : 0 ≤ ε*(schedulerConductance K m)^5/(2*(C : ℝ)^2) := by
    unfold schedulerConductance
    positivity
  have initialUpdate : (0 : ℝ) ≤ updateBudget B m 0 ε := by
    have logNonnegative : 0 ≤ logCapacity m := by
      unfold logCapacity
      have base : (1 : ℝ) ≤ ((max 2 m : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ max 2 m by omega)
      linarith [Real.log_nonneg base]
    simp only [updateBudget,B,bernsteinResourceBounds,Nat.cast_zero,zero_add,mul_one]
    dsimp [rate]
    positivity
  exact bernsteinInitialized_path_of_replay_exits decomposer C K samplingK d slots n m T maxBirth strength
    ε A B samplerBounds G S (fun _ => 0) full etaNonnegative initialUpdate _
    boundary.first boundary.update

private theorem bernstein59_dense_of_installed_boundaries (reference : BernsteinSamplerReference)
    (runtime : Bernstein59InstalledBoundaries) :
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler := by
  exact bernstein59_dense_of_installed_execution reference (bernstein59_initialized_from_boundaries runtime)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

theorem solution :
  (∀ (P pre post child : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T resume slots maxBirth : ℕ) (C φ ε A : ℝ) (B samplerBounds : ResourceBounds)
    (G : Graph) (S : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop)
    (startupRun :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∃ ticks,
        let arrived := step^[ticks] (({G := G} : InteractionState),tapes)
        let frame := publicationSnapshot arrived.1
        arrived.1.outputs = [] ∧ (frame.work : ℝ) ≤ initBudget B n m ε ∧
          Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
          carry frame frame (step arrived))
    (unitUpdate :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∀ first prior state, BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
        state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
        ∀ add id u v, state.1.message = forwardedMessage add id u v 1 →
          state.1.outputs.length < T+1 ∧
          ∃ ticks,
            let arrived := step^[ticks] state
            let frame := publicationSnapshot arrived.1
            arrived.1.outputs = state.1.outputs ∧
              (frame.work : ℝ)-first.work ≤ updateBudget B m state.1.outputs.length ε ∧
              Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
              carry first frame (step arrived)),
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 2 ∧
        StoredChild regs (atContext t.1.machine 1) ready.root ∧
        ticks = bernsteinReplayExitTicks s.machine ∧
        SchedulerRootRestoreFrame s.machine t.1.machine ∧
        ∃ next : BernsteinPublishReady publishPre (RAMImplementation.sampledRefreshProgram strength) regs C φ ε A B n m maxBirth t.1,
          next.pieces = ready.pieces ∧ next.samplers = ready.samplers ∧
            BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) next.ledger t.2 authority ∧
            next.ledger.slot = ready.cursor.pieces.slot ∧ next.ledger.paused = ready.cursor.pieces.paused) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {tapes : Fin (slots+1) → BucketTape} {first : Bool} {origin : ArithmeticState}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory first limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (oneFrame : root.outputs.length = s.outputs.length+1)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = s.outputs++[frame] ∧ out.1.work = s.work+(ticks+1) ∧ out.1.work = frame.work ∧ out.2 = tapes ∧
      BernsteinAfterPublication publishPre n m frame out.1 ∧ Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      (∃ carried : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
        frame out.1 out.2 authority, carried.root = root ∧ carried.pieces = ready.pieces ∧ carried.samplers = ready.samplers ∧
          carried.rootYield.tick = rootYield.tick ∧ carried.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
          BernsteinLedgerPublicationMatch ready.cursor.pieces carried.ledger) ∧
      BernsteinReplayMemory false limit out.1.machine out.1.machine ∧ out.1.machine.nr 63 = 2 ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory true limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reach : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (({G := G} : InteractionState),full) = (s,tapes)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ frame.work = s.work+(ticks+1) ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate birthRate eraseRate elapsed : ℕ} {ε C φ A : ℝ} {B : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {oldState s root : InteractionState}
    {full oldUnread tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {first prior sourceFrame : Snapshot}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior oldState oldUnread authority)
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory false limit origin s.machine) (tag : s.machine.nr 63 = 2)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (unitPrefix : ∀ i ≤ rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (reported : root.outputs = old.publication.root.outputs++[sourceFrame]) (publicUnchanged : s.outputs = oldState.outputs)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (oldState,oldUnread) = (s,tapes))
    {editCount retired nativeTicks rootTicks scanTicks childTicks : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum sourceFrame.H.length childTicks (s.machine.nr 59))
    (allocated : s.machine.nr 59 ≤ oldState.machine.nr 59+sourceFrame.H.length)
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : root.work = old.publication.root.work+nativeTicks)
    (preWork : oldState.work ≤ s.work)
    (preBudget : s.work ≤ oldState.work+rootTicks+scanTicks+childTicks+2)
    (bitPositive : 0 < bits) (edits : editCount ≤ sourceFrame.H.length) (retire : retired ≤ sourceFrame.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = oldState.outputs++[frame] ∧
      out.1.work = frame.work ∧ out.1.work = s.work+(ticks+1) ∧ out.1.machine.nr 59 = s.machine.nr 59 ∧
      SchedulerRootRestoreFrame s.machine out.1.machine ∧
      ∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = accounts.charge.accounts) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (decomposer : OnlineProgram) (C K samplingK d slots n m T maxBirth strength : ℕ)
    (ε A : ℝ) (B samplerBounds : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (tapes : Fin (slots+1) → BucketTape)
    (nonnegative : 0 ≤ ε*(schedulerConductance K m)^5/(2*(C : ℝ)^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := (entry+schedulerBodyLength decomposer)+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child) regs
      schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    let φ := schedulerConductance K m
    let bits := (d+1)*capacityBits m
    let floor := 32*2^bits
    let step := bernsteinRoutedStep slots P n m T ε G S
    (∃ ticks childPC, let exit := step^[ticks] (({G := G} : InteractionState),tapes)
      let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
      Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
        exit.1 exit.2 authority) ∧ exit.1.outputs = [] ∧
      ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε ∧
      carry (publicationSnapshot atYield.1) (publicationSnapshot atYield.1) (step atYield)) →
    (∀ pre : OnlineProgram, pre.length = loc.publish → ∀ first prior state,
      BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
      state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
      ∀ add id u v, state.1.message = forwardedMessage add id u v 1 → state.1.outputs.length < T+1 ∧
        ∃ ticks childPC, let exit := step^[ticks] state
          let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
          Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
            exit.1 exit.2 authority) ∧ exit.1.outputs = state.1.outputs ∧
          ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ)-first.work ≤
            updateBudget B m state.1.outputs.length ε ∧ carry first (publicationSnapshot atYield.1) (step atYield)) →
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) ∧
  (∀ (realize : Bernstein59InstalledBoundaries),
    BernsteinInitializedExecution) ∧
  (∀ (reference : BernsteinSamplerReference)
    (runtime : Bernstein59InstalledBoundaries),
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler) :=
  ⟨@bernsteinFramePath_of_publications,
    @BernsteinReplayExit.to_publication,
    @BernsteinReplayExit.publish_state,
    @BernsteinReplayExit.publish_initial,
    @BernsteinReplayExit.publish_update,
    @bernsteinInitialized_path_of_replay_exits,
    @bernstein59_initialized_from_boundaries,
    @bernstein59_dense_of_installed_boundaries⟩

#print axioms solution
