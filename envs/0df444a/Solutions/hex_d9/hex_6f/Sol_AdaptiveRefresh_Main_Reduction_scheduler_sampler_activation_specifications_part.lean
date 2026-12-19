-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_activation_specifications_part
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T16:08:30.976941+00:00
-- url     : https://prove2.me/submissions/2a61d486-2934-4e15-acd7-b1f8cb19b30c

import Definitions.hex_a7.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsBatch
import Definitions.hex_db.hex_0a.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerLifetime
import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Theorems.hex_6e.hex_41.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_configuration_specifications
import Theorems.hex_a9.hex_e4.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_lifetime_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1350000
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

set_option linter.defProp false in
private abbrev configurableAdditive_run := @scheduler_sampler_configuration_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev configurableAdditive_yield_iff := @scheduler_sampler_configuration_specifications.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev samplerActivation_visible := @scheduler_sampler_lifetime_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev samplerActivation_interaction_after_inactive := @tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev onlineRun_registers_supported := @scheduler_child_context_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev successful_child_prefix := @scheduler_child_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev ChildCheckpoint.output_count_le_birth := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev PieceBatch.samplerActivation_checkpoint_live_sublist := @piece_batch_specifications.2.1

set_option linter.defProp false in
private abbrev deliver_empty_message := @scheduler_yield_guard_specifications.1

set_option linter.defProp false in
private abbrev onlineRun_next_output_of_done := @scheduler_yield_guard_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev resumeYield_accepts := @scheduler_yield_guard_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev pausedYield_visible_frame := @scheduler_yield_guard_specifications.2.2.1

set_option linter.defProp false in
private abbrev onlineRun_same_outputs_graph := @scheduler_yield_guard_specifications.2.2.2.2.2.1

private theorem sampler_pause_machine (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (ω : BucketTape) (s : InteractionState) (running : s.done = false) (live : s.machine.halted = false)
    (fetch : P[s.machine.pc]? = some .yield) :
    (pausedYield P n m 0 T η G true ω s).machine = {s.machine with pc := s.machine.pc+1} := by
  simp [pausedYield,onlineStep,running,live,fetch,deliver_empty_message]

private theorem deliver_eraseFromPiece (n m : ℕ) (p : ExpanderPiece) (id : ℕ)
    (hLive : ∃ e ∈ p.live, e.id = id) :
    deliver n m 0 true p.live ([1, id], []) = some (eraseFromPiece p id).live := by
  simp only [deliver, if_pos hLive, eraseFromPiece]
  congr 2
  funext e
  by_cases he : e.id = id <;> simp [he]

private noncomputable def SchedulerSamplerCheckpoint.after_activation (strength : ℕ) (η : ℝ) (b : PieceBatch)
    (S : Strategy) (ω : BucketTape) (start ticks : ℕ) (ch : InteractionState)
    (mounted : ch = supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0
      (interaction (RAMImplementation.sampledRefreshProgram strength) b.start.parent.length b.start.live.length 0 b.start.live.length
        η b.start.live true S ω start))) :
    let P := configurableAdditiveProgram 2000 2001
    let v := (onlineStep P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω)^[ticks] ch
    v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield →
    SchedulerSamplerCheckpoint strength η b S ω
      (pausedYield P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true ω v) := by
  dsimp only
  intro running alive fetch
  let P := RAMImplementation.sampledRefreshProgram strength
  let Q := configurableAdditiveProgram 2000 2001
  let s := interaction P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω (ticks+start)
  let v := (onlineStep Q b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω)^[ticks] ch
  let before := interaction P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω start
  let step := onlineStep P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω
  have resumed : step^[ticks] before = s := by
    change step^[ticks] (step^[start] {G := b.start.live}) = step^[ticks+start] {G := b.start.live}
    rw [Function.iterate_add_apply]
  have same : v = supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0 s) := by
    have executed := configurableAdditive_run strength b.start.parent.length b.start.live.length 0 b.start.live.length
      η b.start.live true S ω before ticks
    dsimp only [v]
    rw [show ch = supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0 before) from mounted]
    have observed : supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0 (step^[ticks] before)) =
        supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0 s) := by rw [resumed]
    exact executed.trans observed
  change v.machine.halted = false at alive
  change v.done = false at running
  change Q[v.machine.pc]? = some .yield at fetch
  rw [same] at alive running fetch
  have sh : s.machine.halted = false := alive
  have sd : s.done = false := running
  have sf : P[s.machine.pc]? = some .yield := (configurableAdditive_yield_iff strength s.machine.pc).mp fetch
  refine ⟨ticks+start,⟨sd,sh,sf⟩,?_⟩
  change pausedYield Q b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true ω v = _
  rw [same]
  simpa only [pausedYield,Function.iterate_one,Function.comp_apply] using
    configurableAdditive_run strength b.start.parent.length b.start.live.length 0 b.start.live.length
      η b.start.live true (fun _ => ([],[])) ω s 1

private theorem schedulerSampler_next_output (strength n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (B : ResourceBounds) (accuracy : Graph → Graph → Prop)
    (success : Successful (RAMImplementation.sampledRefreshProgram strength) B n m 0 T η G true S accuracy ω)
    (start : ℕ) (ch : InteractionState)
    (state : ch = supplyRealParameter 2000 (10000*strength : ℕ)
      (supplyRealParameter 2001 0 (interaction (RAMImplementation.sampledRefreshProgram strength) n m 0 T η G true S ω start)))
    (running : ch.done = false) :
    ∃ k, ch.outputs.length <
      ((onlineStep (configurableAdditiveProgram 2000 2001) n m 0 T η G true S ω)^[k] ch).outputs.length := by
  let source := RAMImplementation.sampledRefreshProgram strength
  let standard := onlineStep source n m 0 T η G true S ω
  let q := interaction source n m 0 T η G true S ω start
  have active : q.done = false := by simpa only [state,supplyRealParameter] using running
  obtain ⟨last,terminal,_⟩ := success
  have before : start ≤ last := by
    by_contra! later
    have frozen := samplerActivation_interaction_after_inactive source n m 0 T η G true S ω later.le (Or.inl terminal)
    dsimp only [q] at active
    rw [frozen,terminal] at active
    contradiction
  have done : (standard^[last-start] q).done = true := by
    change (standard^[last-start] (standard^[start] {G := G})).done = true
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel before]
    exact terminal
  obtain ⟨k,many⟩ := onlineRun_next_output_of_done q active (last-start) done
  refine ⟨k,?_⟩
  rw [state]
  have run := configurableAdditive_run strength n m 0 T η G true S ω q k
  change (onlineStep (configurableAdditiveProgram 2000 2001) n m 0 T η G true S ω)^[k]
      (supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0 q)) = _ at run
  rw [show interaction (RAMImplementation.sampledRefreshProgram strength) n m 0 T η G true S ω start = q from rfl,run]
  exact many

private theorem schedulerErase_virtual_resume {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {s : ArithmeticState} (ledger : SchedulerLiveLedger regs batches s) (b : PieceBatch) (member : b ∈ batches)
    (id : ℕ) (present : ∃ e ∈ b.checkpoint.live, e.id = id)
    (time : (ledger.paused b.start.key).outputs.length ≤ b.start.live.length) :
    let resumed := resumeYield b.start.parent.length b.start.live.length 0 b.start.live.length true
      (ledger.paused b.start.key) ([1,id],[])
    resumed.G = (eraseFromPiece b.checkpoint id).live ∧ resumed.done = false ∧ resumed.message = ([1,id],[]) ∧
      resumed.outputs = (ledger.paused b.start.key).outputs ∧ resumed.machine = (ledger.paused b.start.key).machine := by
  apply resumeYield_accepts time
  rw [ledger.graph b member]
  exact deliver_eraseFromPiece _ _ _ _ present

private theorem schedulerSampler_activation_ready (strength rowCap : ℕ) (η : ℝ) (b : PieceBatch)
    (S : Strategy) (ω : BucketTape) (B : ResourceBounds) (start : ℕ) (ch : InteractionState)
    (regs : List (Bool × ℕ))
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (supported : RegistersSupported regs ch.machine) (running : ch.done = false)
    (born : b.start.live = b.checkpoint.birth) (labels : b.start.parent = b.checkpoint.parent)
    (liveNow : ch.G = b.checkpoint.live) (fits : b.start.live.length ≤ rowCap)
    (mounted : ch = supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0
      (interaction (RAMImplementation.sampledRefreshProgram strength) b.start.parent.length b.start.live.length 0 b.start.live.length
        η b.start.live true S ω start)))
    (success : Successful (RAMImplementation.sampledRefreshProgram strength) B b.start.parent.length b.start.live.length 0
      b.start.live.length η b.start.live true S
      (fun live H => opNorm (laplacian b.start.parent.length H-laplacian b.start.parent.length live) ≤
        η*initialMaxDegree b.start.parent.length b.start.live) ω) :
    let P := configurableAdditiveProgram 2000 2001
    let n := b.start.parent.length
    let m := b.start.live.length
    let run := onlineStep P n m 0 m η b.start.live true S ω
    (∃ i, ch.outputs.length < (run^[i] ch).outputs.length) ∧
    ∀ ticks, let v := run^[ticks] ch
      v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      (readOutput v.machine).length ≤ rowCap ∧
      RegistersSupported regs (pausedYield P n m 0 m η b.start.live true ω v).machine ∧
      ∀ i (hi : i < (readOutput v.machine).length), let edge := (readOutput v.machine)[i]'hi
        edge.u < n ∧ edge.v < n := by
  let P := configurableAdditiveProgram 2000 2001
  let n := b.start.parent.length
  let m := b.start.live.length
  let run := onlineStep P n m 0 m η b.start.live true S ω
  have cover (op : OnlineInstruction) (inCode : op ∈ P) (r : Bool × ℕ) (dest : destination op = some r) : r ∈ regs := by
    apply tracked
    simp only [switchRegisters,List.mem_eraseDups,List.mem_filterMap,List.nil_append]
    exact ⟨op,inCode,dest⟩
  refine ⟨schedulerSampler_next_output strength n m m η b.start.live S ω B _ success start ch mounted running,?_⟩
  intro ticks
  dsimp only
  intro active alive atYield prior
  let v := run^[ticks] ch
  let paused := pausedYield P n m 0 m η b.start.live true ω v
  have parked := SchedulerSamplerCheckpoint.after_activation strength η b S ω start ticks ch mounted active alive atYield
  have state := pausedYield_visible_frame (ω := ω) (b := 0) (T := m) (n := n) (m := m) (ε := η)
    (G := b.start.live) (dec := true) active alive atYield
  have current : paused.G = b.checkpoint.live := state.2.1.trans ((onlineRun_same_outputs_graph ch ticks prior).trans liveNow)
  have same : readOutput paused.machine = readOutput v.machine := by
    have machine := sampler_pause_machine P n m m η b.start.live ω v active alive atYield
    have visible := congrArg readOutput machine
    exact visible
  obtain ⟨certificate⟩ := samplerActivation_visible parked born labels current fits success
  have count := certificate.output_count_le_birth (by rw [← born]; exact b.samplerActivation_checkpoint_live_sublist)
  have buildSupport : RegistersSupported regs v.machine := onlineRun_registers_supported P regs cover n m 0 m η b.start.live
    true S ω ch supported ticks
  have savedSupport : RegistersSupported regs paused.machine := onlineRun_registers_supported P regs cover n m 0 m η b.start.live
    true (fun _ => ([],[])) ω v buildSupport 1
  obtain ⟨_,_,bounds⟩ := successful_child_prefix certificate.success
  obtain ⟨k,j,w,out⟩ := certificate.visible
  have validity := (bounds k j _ out).1
  rw [same] at count validity
  refine ⟨count.trans (by rwa [← born]),savedSupport,?_⟩
  intro i hi
  have e := validity.2 ((readOutput v.machine)[i]'hi) (List.getElem_mem hi)
  have parentCount : b.checkpoint.parent.length = n := by rw [← labels]
  exact ⟨by simpa only [parentCount] using e.1,by simpa only [parentCount] using e.2.1⟩

private theorem samplerActivation_parkedCheckpoint : (∀ (strength : ℕ) (η : ℝ) (b : PieceBatch)
    (S : Strategy) (ω : BucketTape) (start ticks : ℕ) (ch : InteractionState)
    (mounted : ch = supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0
      (interaction (RAMImplementation.sampledRefreshProgram strength) b.start.parent.length b.start.live.length 0 b.start.live.length
        η b.start.live true S ω start))),
    let P := configurableAdditiveProgram 2000 2001
    let v := (onlineStep P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω)^[ticks] ch
    v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield →
    Nonempty (SchedulerSamplerCheckpoint strength η b S ω
      (pausedYield P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true ω v))) := by
  intro strength η b S ω start ticks ch mounted
  dsimp only
  intro running alive fetch
  exact ⟨SchedulerSamplerCheckpoint.after_activation strength η b S ω start ticks ch mounted running alive fetch⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

theorem solution : scheduler_sampler_activation_proposition :=
  ⟨@schedulerSampler_next_output, @schedulerErase_virtual_resume, @schedulerSampler_activation_ready, @samplerActivation_parkedCheckpoint⟩

#print axioms solution
