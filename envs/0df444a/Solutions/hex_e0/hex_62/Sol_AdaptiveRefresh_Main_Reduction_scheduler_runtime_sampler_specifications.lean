-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_runtime_sampler_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T16:39:16.789049+00:00
-- url     : https://prove2.me/submissions/2e95d1f5-d0cc-4829-ac02-d4581bb6f907

import Definitions.hex_95.hex_00.Def_AdaptiveRefresh_Main_Reduction_SchedulerRuntimeSampler
import Theorems.hex_a6.hex_69.Thm_AdaptiveRefresh_Main_Reduction_scheduler_mounted_edits_batch_specifications
import Theorems.hex_1c.hex_e1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_runtime_carry_specifications
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_65.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_cost_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_a9.hex_e4.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_lifetime_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction



universe bundle_u1 bundle_u27 bundle_u28 bundle_u29 bundle_u30 bundle_u31 bundle_u32 bundle_u33

set_option linter.defProp false in
private abbrev scheduler_mounted_edit_specifications := @scheduler_mounted_edits_batch_specifications.2.2

set_option linter.defProp false in
private abbrev schedulerReplay_liveBirth := @scheduler_mounted_edit_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_liveErase := @scheduler_mounted_edit_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_installed_control_specifications := @scheduler_installed_runs_specifications.1

set_option linter.defProp false in
private abbrev SchedulerPrivateVisit.context_before_callback := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinInstalled_birthLaunch_quiet := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_birthHeader_quiet := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_delivery_monitor_specifications := @scheduler_probability_specifications.{bundle_u1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.1

set_option linter.defProp false in
private abbrev scheduler_first_birth_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, bundle_u27, bundle_u28, bundle_u29, bundle_u30, bundle_u31, bundle_u32, bundle_u33, 0}.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_child_failure_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev routedReadRun_tape_view := @scheduler_delivery_monitor_specifications.{bundle_u1}.1

set_option linter.defProp false in
private abbrev schedulerFirstBirth_at_fresh_entry := @scheduler_first_birth_specifications.{0, 0, 0, 0, 0, 0, 0}.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinChildBad_sampler_at_birth := @scheduler_child_failure_specifications.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinQuiet.raw_history := @scheduler_quiet_control_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.append := @scheduler_quiet_control_specifications.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.no_draw := @scheduler_quiet_control_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinCheckpointTime.extend := @scheduler_quiet_control_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_invariant_specifications := @scheduler_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_reach_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_archive_specifications := @scheduler_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_resume_delivery_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_slot_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_visit_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_ledger_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLedgerObservation.private_step_at := @scheduler_ledger_observation_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerPrivateVisit.absolute_count := @scheduler_visit_observation_specifications.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.monitor_ordinal := @scheduler_slot_observation_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_delivery_certificate_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinMonitor_slot_inactive := @scheduler_slot_observation_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinMonitor_callback_step := @scheduler_slot_observation_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinMonitor_no_callbacks := @scheduler_slot_observation_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinMonitor_advance_counter := @scheduler_delivery_certificate_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSlotObservation.renew := @scheduler_delivery_certificate_specifications.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.create_fresh := @scheduler_replay_invariant_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.erase_present := @scheduler_replay_invariant_specifications.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayMemory.private_activation := @scheduler_replay_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayReach.fresh_tape := @scheduler_replay_reach_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinUnusedSlot.extend := @scheduler_replay_reach_specifications.1

set_option linter.defProp false in
private abbrev BernsteinReplayReach.advance := @scheduler_replay_reach_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.forget_authority := @scheduler_sampler_archive_specifications.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.keep := @scheduler_sampler_archive_specifications.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.output_rows := @scheduler_sampler_archive_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev Bernstein59ResumeAnchor.delivers := @scheduler_resume_delivery_specifications.1

set_option linter.defProp false in
private abbrev BernsteinLiveSampler.current_snapshot := @scheduler_sampler_lifetime_specifications.2.1

set_option linter.defProp false in
private abbrev BernsteinLiveSampler.erase_count := @scheduler_sampler_lifetime_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLiveSampler.has_deletion_room := @scheduler_sampler_lifetime_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev successful_child_work_from_birth := @scheduler_child_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev lastRemovalRank_eq_zero := @scheduler_frame_normalization_specifications.2.2.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinRouted_preserves_other_slot := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernstein_no_draw_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_child_birth_charge := @scheduler_cost_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_child_birth_records := @scheduler_cost_specifications.2.2.2.2.1

private theorem BernsteinQuiet.unused_at_end
    {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {forbidden : List ℕ} {ω : BucketTape}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (fresh : s.machine.nr 59 ≤ slot.val)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : entry ∈ forbidden)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2) :
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time) := by
  let run := onlineStep P n m 0 T ε G false S ω
  let step := bernsteinRoutedStep slots P n m T ε G S
  have routes (i : ℕ) (bound : i ≤ ticks) : step^[i] (s,unread) = (run^[i] s,unread) :=
    schedulerRouted_of_no_draw slots P n m T ε G S s unread ω i
      (bernstein_no_draw_prefix P n m T ε G S ω s history i bound)
  refine (prior.unused slot fresh).extend (ticks := ticks) ?_
  intro i hi
  dsimp only
  rw [prior.position]
  refine ⟨?_,?_⟩
  · intro visit
    have pc : (step^[i] (s,unread)).1.machine.pc = entry := visit.2.2.1
    exact quiet.avoid i hi (pc ▸ «protected»)
  · intro draws
    rw [routes i hi.le] at draws
    obtain ⟨running,live,reg,fetch⟩ := draws
    dsimp only at running live fetch
    have same := bernstein_no_draw_prefix P n m T ε G S ω s history i hi.le
    have next := bernstein_no_draw_prefix P n m T ε G S ω s history (i+1) (by omega)
    have inc : ((run^[i+1] s).history.2.2).length = ((run^[i] s).history.2.2).length+1 := by
      rw [Function.iterate_succ_apply']
      simp only [run] at running live fetch
      simp [run,onlineStep,running,live,fetch]
    change (run^[i] s).history.2.2 = s.history.2.2 at same
    change (run^[i+1] s).history.2.2 = s.history.2.2 at next
    rw [same,next] at inc
    omega

private theorem BernsteinReplayReach.advance_child_visit
    {P : OnlineProgram} {slots entry n m T time mount callback lo hi ticks selected : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (reach : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    {callbackEnd : ℕ}
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected ticks callbackEnd)
    (prepare : BernsteinQuiet P slots n m T ε G S (s,unread) mount [entry])
    (callbackPast : entry < callback)
    (context : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected)
    (selectedFits : selected < slots+1)
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (issued : selected < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) t.1 t.2 ∧
      ∀ j : Fin (slots+1), j.val ≠ selected → t.2 j = unread j := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  have usesSelected (i : ℕ) (before : i < ticks) :
      let q := (step^[i] (s,unread)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 = selected := by
    dsimp only
    intro hit
    by_cases settingUp : i < mount
    · rcases hit with pc | read
      · exact (prepare.avoid i settingUp (List.mem_singleton.mpr pc)).elim
      · exact (prepare.no_draw i settingUp read).elim
    by_cases inside : i < visit.index
    · exact context i (by omega) inside
    obtain ⟨above,_,quiet,_⟩ := visit.callbackWindow i (by omega) before
    rcases hit with pc | read
    · exact (ne_of_gt (callbackPast.trans_le above) pc).elim
    · exact (quiet read).elim
  refine ⟨reach.advance (ticks := ticks) allocation (fun i hi hit => (usesSelected i hi hit).trans_lt issued),?_⟩
  intro j different
  apply bernsteinRouted_preserves_other_slot j
  intro i hi
  dsimp only
  intro draw same
  have active := congrArg Fin.val same
  have selectedAt := usesSelected i hi (Or.inr draw)
  change ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected at selectedAt
  simp [schedulerActiveSlot,selectedAt,show selected ≤ slots by omega] at active
  exact different active.symm

private theorem SchedulerChildVisit.monitorScope
    {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (slot : Fin (slots+1))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback,resume])
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = slot.val) :
    let state i := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
    (∀ i < ticks, (state i ∈ schedulerPauseEvent decomposition callback ∨
      state i ∈ schedulerDrawStates P ∨ state i ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots (state i))) →
      schedulerActiveSlot slots (state i) = slot) ∧
    (∀ i < ticks, (state i).machine.pc ≠ resume) := by
  let state i := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
  have resumeAbsent (i : ℕ) (bound : i < ticks) : (state i).machine.pc ≠ resume := by
    intro atResume
    by_cases before : i < mount
    · exact setup.avoid i before (by simp [state,atResume])
    · by_cases active : i < visit.index
      · have location := visit.nativeWindow i (by omega) active
        exact (Nat.not_lt_of_ge nativeBefore) (atResume ▸ location.2)
      · have location := (visit.callbackWindow i (by omega) bound).2.1
        exact (Nat.not_lt_of_ge returnBefore) (atResume ▸ location)
  refine ⟨?_,resumeAbsent⟩
  intro i bound event
  by_cases before : i < mount
  · have avoided := setup.avoid i before
    rcases event with pause | draw | resume
    · change (state i).machine.pc = decomposition ∨ (state i).machine.pc = callback at pause
      exact (avoided (by simp only [List.mem_cons,List.mem_singleton]; tauto)).elim
    · exact (setup.no_draw i before draw).elim
    · exact (resumeAbsent i bound resume.2.2.1).elim
  · by_cases atMost : i ≤ visit.index
    · have nr : (state i).machine.nr 1 = slot.val := by
        rcases lt_or_eq_of_le atMost with early|rfl
        · exact nativeContext i (by omega) early
        · exact visit.callbackSlot
      apply Fin.ext
      simp [state,schedulerActiveSlot,nr,slot.isLt]
    · obtain ⟨lower,_,noDraw,strict⟩ := visit.callbackWindow i (by omega) bound
      rcases event with pause | draw | resume
      · change (state i).machine.pc = decomposition ∨ (state i).machine.pc = callback at pause
        exact (pause.elim (ne_of_gt (rootBefore.trans_le lower)) (ne_of_gt (strict returns (by omega)))).elim
      · exact (noDraw draw).elim
      · exact (resumeAbsent i bound resume.2.2.1).elim

private theorem bernsteinFreshChild_success
    (P : OnlineProgram) (slots entry decompCallback pieceCallback resume K n m T : ℕ)
    (ε confidence η : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (time : ℕ)
    (mounted : InteractionState) (parents : List ℕ) (edges : Graph)
    (reached : ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1 = mounted)
    (active : mounted ∈ schedulerLiveEntry slots entry slot)
    (first : ∀ i < time,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1 ∉
        schedulerLiveEntry slots entry slot)
    (fresh : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot)
    (input : ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]))
    (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (good : full ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P ε confidence η G S slot) :
    let bits := capacityBits (max 2 m)
    let native := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram native) (RAMImplementation.sampledTransferBounds native ((bits : ℝ)*confidence))
      parents.length edges.length 0 edges.length η edges true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S full slot)
      (fun live output => opNorm (laplacian parents.length output-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) (full slot) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let read := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
  let start : InteractionState := {G := G}
  let counted k := read^[k] (start,fun _ => 0)
  let actual k := step^[k] (start,full)
  have view (k : ℕ) : actual k = ((counted k).1,unreadActivationTapes full (counted k).2) := by
    have initial : unreadActivationTapes full (fun _ => 0) = full := by
      funext slot i
      simp [unreadActivationTapes]
    simpa only [actual,counted,initial,step,bernsteinRoutedStep,read] using
      routedReadRun_tape_view (schedulerDrawStates P) advance (schedulerActiveSlot slots) full start (fun _ => 0) k
  have stateView (k : ℕ) : (step^[k] (start,full)).1 = (counted k).1 := congrArg Prod.fst (view k)
  have unused (k : ℕ) (before : k ≤ time) : (counted k).2 slot = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have prior := ih (by omega)
      have next : counted (k+1) = read (counted k) := by
        change read^[k+1] (start,fun _ => 0) = _
        rw [Function.iterate_succ_apply']
      rw [next]
      by_cases draw : (counted k).1 ∈ schedulerDrawStates P
      · have drawAt : (step^[k] (start,full)).1 ∈ schedulerDrawStates P := by rw [stateView]; exact draw
        have notSelected := fresh k (by omega) drawAt
        change schedulerActiveSlot slots (step^[k] (start,full)).1 ≠ slot at notSelected
        rw [stateView] at notSelected
        simpa [read,routedReadStep,draw,routedTapeStep,Function.update_of_ne notSelected.symm]
          using prior
      · simpa [read,routedReadStep,draw] using prior
  have atMount : (counted time).1 = mounted := by
    rw [← reached,show ((step^[time]) (start,full)).1 = (actual time).1 from rfl,view]
  have birth := schedulerFirstBirth_at_fresh_entry slots entry n m T P ε G S full slot time mounted
    atMount active (fun i early => by
      have before : (step^[i] (start,full)).1 ∉ schedulerLiveEntry slots entry slot := first i early
      rw [stateView] at before
      exact before) (unused time le_rfl)
  exact bernsteinChildBad_sampler_at_birth slots entry decompCallback pieceCallback resume K n m T
    P ε confidence η G S slot full mounted parents.length edges birth input valid unit good

private theorem bernsteinFreshChild_success_atMount
    {P : OnlineProgram} {slots entry decompCallback pieceCallback resume K n m T : ℕ}
    {ε confidence η : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {time : ℕ} {mounted : InteractionState}
    {parents : List ℕ} {edges : Graph}
    (position : ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1 = mounted)
    (arrived : mounted ∈ schedulerLiveEntry slots entry slot)
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (input : ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]))
    (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (success : ∀ u, full ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T
      P ε confidence η G S u) :
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram strength) (RAMImplementation.sampledTransferBounds strength ((bits : ℝ)*confidence))
      parents.length edges.length 0 edges.length η edges true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S full slot)
      (fun live output => opNorm (laplacian parents.length output-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) (full slot) :=
  bernsteinFreshChild_success P slots entry decompCallback pieceCallback resume K n m T ε confidence η G S
    full slot time mounted parents edges position arrived (fun i early => (prior i early).1)
    (fun i early => (prior i early).2) input valid unit (success slot)

private theorem BernsteinQuiet.birth_success
    {P : OnlineProgram} {slots entry rootCallback childCallback resume K n m T time ticks : ℕ}
    {ε confidence η : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {forbidden : List ℕ}
    {parents : List ℕ} {edges : Graph}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (fresh : s.machine.nr 59 ≤ slot.val)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : entry ∈ forbidden)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (good : ∀ u, full ∉ bernsteinChildBad slots entry rootCallback childCallback resume K
      n m T P ε confidence η G S u) :
    let mounted := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    mounted.machine.pc = entry → mounted.done = false → mounted.machine.halted = false →
    mounted.machine.nr 1 = slot.val → ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]) →
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram strength) (RAMImplementation.sampledTransferBounds strength ((bits : ℝ)*confidence))
      parents.length edges.length 0 edges.length η edges true
      (schedulerInducedStrategy slots rootCallback childCallback resume P n m T ε G S full slot)
      (fun live output => opNorm (laplacian parents.length output-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) (full slot) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let mounted := (step^[ticks] (s,unread)).1
  dsimp only
  intro pc ready live active input
  have position : (step^[ticks+time] (({G := G} : InteractionState),full)).1 = mounted := by
    rw [Function.iterate_add_apply, prior.position]
  have selected : schedulerActiveSlot slots mounted = slot := by
    apply Fin.ext
    change mounted.machine.nr 1 = slot.val at active
    simp only [schedulerActiveSlot,active,dif_pos slot.isLt]
  have arrived : mounted ∈ schedulerLiveEntry slots entry slot :=
    ⟨ready,live,pc,selected⟩
  exact bernsteinFreshChild_success_atMount position arrived
    (quiet.unused_at_end prior fresh «protected» history) input valid unit good

private theorem bernsteinReplay_erase_certificate {callbackRate : ℕ} {Authorized : ℕ → Strategy → BucketTape → Prop}
    {Track : (ℕ → InteractionState) → ℕ → ℕ → InteractionState →
      (ℕ → ℕ) → (ℕ → InteractionState) → ArithmeticState → Prop}
    {P replayPre : OnlineProgram} {regs : List (Bool × ℕ)}
    {childPC bits floor slots limit n m T strength maxBirth key id : ℕ} {ε η : ℝ} {B : ResourceBounds}
    {G rows : Graph} {S : Strategy} {s : InteractionState}
    {unread : Fin (slots+1) → BucketTape} {scan : FrameScanState} {rest : List PieceEdit}
    {origin : ArithmeticState} {initial : Bool} {final : List PieceBatch}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (stillLive : .remove key ∉ rest)
    (choose : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread (some Authorized))
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (execute : ∀ b ∈ scan.batches, ∀ selected : b.start.key = key,
      (∃ e ∈ b.checkpoint.live, e.id = id) → ∀ fit : ready.pieces.slot b.start.key < slots+1,
      ∀ actual : BernsteinLiveSampler strength maxBirth B η b (ready.pieces.paused b.start.key),
      unread ⟨ready.pieces.slot b.start.key,fit⟩ = (fun i =>
        actual.tape ((ready.pieces.paused b.start.key).history.2.2.length+i)) →
      let original : PieceEdit := .eraseEdge b.start.key id
      Authorized (ready.pieces.slot b.start.key) actual.strategy actual.tape →
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan original) rest t.1,
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+ticks ∧
        Nonempty (SchedulerSamplerCheckpoint strength η {b with erasedRev := id::b.erasedRev}
          actual.strategy actual.tape (next.pieces.paused b.start.key)) ∧
        next.pieces.slot = ready.pieces.slot ∧ t.1.machine.nr 59 = s.machine.nr 59 ∧
        (∀ other, other ≠ b.start.key → next.pieces.paused other = ready.pieces.paused other) ∧
        (next.pieces.paused b.start.key).outputs.length = (ready.pieces.paused b.start.key).outputs.length+1 ∧
        t.2 = Function.update unread ⟨ready.pieces.slot b.start.key,fit⟩
          (fun i => actual.tape ((next.pieces.paused b.start.key).history.2.2.length+i)) ∧
        SchedulerPrivateTransition s.machine t.1.machine (ready.pieces.slot b.start.key) ∧
        SchedulerPrivateArrays (3*(limit*maxBirth+1)) ((ready.pieces.buffers b.start.key).nr 19)
          (ready.pieces.slot b.start.key) s.machine t.1.machine ∧
        BernsteinDeletionReceipt (ready.pieces.paused b.start.key) (next.pieces.paused b.start.key) callbackRate ticks ∧
        Track (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1) (ready.pieces.slot b.start.key) ticks (next.pieces.paused b.start.key) next.pieces.slot next.pieces.paused (next.pieces.buffers b.start.key)) :
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan (.eraseEdge key id)) rest t.1,
        BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 (some Authorized) ∧
        BernsteinReplayMemory initial limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.work = s.work+ticks ∧ t.1.machine.nr 59 = s.machine.nr 59 ∧
          SchedulerPrivateArrays (3*(limit*maxBirth+1)) ((ready.pieces.buffers key).nr 19)
            (ready.pieces.slot key) s.machine t.1.machine ∧
          BernsteinDeletionReceipt (ready.pieces.paused key) (next.pieces.paused key) callbackRate ticks ∧
          Track (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1) (ready.pieces.slot key) ticks (next.pieces.paused key) next.pieces.slot next.pieces.paused (next.pieces.buffers key) := by
  obtain ⟨b,member,selected,edge⟩ := logical.erase_present stillLive
  subst key
  obtain ⟨fit,actual,tapeAt,authorized⟩ := choose b member
  obtain ⟨ticks,next,outputs,graph,work,checkpoint,slotsKept,allocation,others,published,shifted,frame,arrays,charged,visit⟩ :=
    execute b member rfl edge fit actual tapeAt authorized
  have ranks := congrArg FrameScanState.ranks logical.identity
  have unmarked : scan.ranks b.start.key = 0 := by
    rw [ranks,lastRemovalRank_eq_zero]
    simpa using stillLive
  obtain ⟨native⟩ := checkpoint
  let changed := {b with erasedRev := id::b.erasedRev}
  have remaining : changed.checkpoint.live.length+changed.erasedRev.length = changed.start.live.length := by
    have decrement : changed.checkpoint.live.length+1 = b.checkpoint.live.length := actual.erase_count edge
    have before := actual.remaining
    change changed.checkpoint.live.length+(b.erasedRev.length+1) = b.start.live.length
    omega
  let advanced : BernsteinLiveSampler strength maxBirth B η changed (next.pieces.paused b.start.key) :=
    ⟨actual.strategy,actual.tape,native,actual.born,actual.labels,actual.capacity,actual.validBirth,actual.unitBirth,
      actual.unitTape,by rw [published,actual.ordinal]; rfl,remaining,actual.success⟩
  have archived : BernsteinSamplerArchive strength maxBirth slots B η next.pieces
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).2 (some Authorized) := by
    intro item itemNext
    have listed : item ∈ scan.batches.map (fun q => if q.start.key = b.start.key then
        {q with erasedRev := id::q.erasedRev} else q) := by
      simpa only [advanceFrameReplay,advancePieceBatches,if_pos unmarked] using itemNext
    obtain ⟨prior,priorMember,equal⟩ := List.mem_map.mp listed
    by_cases keyAt : prior.start.key = b.start.key
    · have same := List.inj_on_of_nodup_map unique priorMember member keyAt
      subst prior
      have itemAt : item = changed := by
        change (if b.start.key = b.start.key then changed else b) = item at equal
        rw [if_pos rfl] at equal
        exact equal.symm
      rw [itemAt]
      have slotAt : next.pieces.slot b.start.key = ready.pieces.slot b.start.key := congrFun slotsKept _
      refine ⟨by change next.pieces.slot b.start.key < slots+1; rwa [slotAt],advanced,?_,?_⟩
      have location : (⟨next.pieces.slot b.start.key,by rwa [slotAt]⟩ : Fin (slots+1)) =
          ⟨ready.pieces.slot b.start.key,fit⟩ := Fin.ext slotAt
      · change ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).2
          ⟨next.pieces.slot b.start.key,_⟩ = fun i =>
          actual.tape ((next.pieces.paused b.start.key).history.2.2.length+i)
        rw [shifted,location,Function.update_self]
      · change Authorized (next.pieces.slot b.start.key) actual.strategy actual.tape
        rwa [slotAt]
    · have itemAt : prior = item := by simpa [keyAt] using equal
      rw [← itemAt]
      apply choose.keep (after := next.pieces) prior priorMember (congrFun slotsKept _) (others prior.start.key keyAt)
      intro bound
      rw [shifted,Function.update_of_ne]
      · exact congrArg unread (Fin.ext (congrFun slotsKept _))
      · intro equalSlot
        have collision := (congrFun slotsKept prior.start.key).symm.trans (congrArg Fin.val equalSlot)
        exact keyAt (congrArg (fun batch : PieceBatch => batch.start.key)
          (List.inj_on_of_nodup_map ready.pieces.slots priorMember member collision))
  have bound := ready.pieces.allocated b member
  have keptMemory := memory.private_activation frame bound.1 (by rw [allocation]; exact bound.2)
    (by rw [allocation]; exact ⟨le_rfl,memory.allocation.2⟩)
  exact ⟨ticks,next,archived,keptMemory,outputs,graph,work,allocation,arrays,charged,visit⟩

set_option maxHeartbeats 1500000 in
private theorem bernsteinReplay_runBirth {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (callback gate erase childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows edges : Graph) (parents : List ℕ)
    (S strategy : Strategy) (ω tape : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (scan : FrameScanState) (key : ℕ) (rest : List PieceEdit) (final : List PieceBatch)
    (initial : Bool) (origin : ArithmeticState)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (logical : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread authority)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (kept : .remove key ∉ rest) (bounds : PositiveBounds B) (ηnonneg : 0 ≤ η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arrayRoom : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (room : s.machine.nr 59 < limit) (tapeRoom : limit ≤ slots+1) (rowFits : maxBirth ≤ 2^bits)
    (authorized : match authority with
      | none => True
      | some valid => valid (s.machine.nr 59) strategy tape)
    (edgeCount : edges.length ≤ maxBirth)
    (validBirth : ValidGraph parents.length edges) (unitBirth : UnweightedInput edges)
    (unitTape : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (nativeRate : ℕ)
    (initialBudget : initBudget B parents.length edges.length η ≤ (nativeRate : ℝ)*(2+parents.length+edges.length))
    (stream : unread ⟨s.machine.nr 59,room.trans_le tapeRoom⟩ = tape)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (descriptorBase : s.machine.nr 57 = 8*2^bits) (inputBase : 18*2^bits ≤ s.machine.nr 58) :
    bernsteinReplay_runBirthSpec (authority := authority) lead tail parkPre parkPost replayPre replayPost birthPre birthPost regs
      callback gate erase childPC bits floor slots limit n m T strength maxBirth ε η B G rows edges parents
      S strategy ω tape s unread scan key rest final initial origin ready logical archive memory kept bounds ηnonneg
      tracked seed arrayRoom room tapeRoom rowFits authorized edgeCount validBirth unitBirth unitTape nativeRate
      initialBudget stream logBase logStride rootStride tolerance packed descriptorBase inputBase := by
  unfold bernsteinReplay_runBirthSpec
  intro child P step header mountTicks replay launch park call support strengthAt successful
  have ranks := congrArg FrameScanState.ranks logical.identity
  have limitFit := memory.limitFits
  rw [ready.cursor.width] at limitFit
  have metadataRoom (slot : ℕ) (fit : slot < 2^bits) :
      3*(limit*maxBirth+1) < metadataHead (atContext s.machine slot) ∧
        metadataHead (atContext s.machine slot)+9 ≤ s.machine.nr 58 := by
    simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),descriptorBase]
    omega
  have separated : 3*(limit*maxBirth+1) < s.machine.nr 58 := by omega
  have metaNew := metadataRoom (s.machine.nr 59) (by omega)
  have metaOld (b : PieceBatch) (member : b ∈ scan.batches) :
      3*(limit*maxBirth+1) < metadataHead (atContext s.machine (ready.pieces.slot b.start.key)) ∧
        metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ s.machine.nr 58 := by
    have allocated := (ready.pieces.allocated b member).2
    exact metadataRoom _ (by omega)
  obtain ⟨natEmpty,realEmpty⟩ : contextBankView s.machine.nm floor bits (s.machine.nr 59) = (fun _ => 0) ∧
      contextBankView s.machine.rm floor bits (s.machine.nr 59) = (fun _ => 0) := by
    constructor
    · funext i
      simpa only [ready.cursor.offset,ready.cursor.width] using (memory.fresh _ room le_rfl i).1
    · funext i
      simpa only [ready.cursor.offset,ready.cursor.width] using (memory.fresh _ room le_rfl i).2
  have actual := schedulerReplay_liveBirth lead tail parkPre parkPost replayPre replayPost birthPre birthPost regs
    callback gate erase childPC bits floor slots limit maxBirth n m T strength ε η G rows edges S strategy ω tape
    s unread scan key parents rest B ready ranks kept logical.create_fresh tracked seed arrayRoom memory.allocation.1
    room (room.trans_le tapeRoom) (by omega) (by omega) natEmpty realEmpty logBase logStride rootStride tolerance
    rowFits edgeCount archive.forget_authority.output_rows stream separated metaNew metaOld replay launch park call support strengthAt successful
  obtain ⟨virtual,ticks,next,outputs,graph,work,charged,checkpoint,whereAt,allocated,others,virtualAt,ordinal,
    shifted,success,frame,arrays,counter,visit,storedInput⟩ := actual
  change (step^[ticks] (s,unread)).2 = _ at shifted
  have mark : scan.ranks key = 0 := by
    rw [ranks,lastRemovalRank_eq_zero]
    simpa using kept
  have memory' := memory.private_activation frame memory.allocation.1 (by omega) (by omega)
  obtain ⟨native⟩ := checkpoint
  let actual : BernsteinLiveSampler strength maxBirth B η (initialPieceBatch (newPiece key parents edges))
      (next.pieces.paused key) :=
    ⟨strategy,tape,native,rfl,rfl,edgeCount,validBirth,unitBirth,unitTape,ordinal,
      by simp [initialPieceBatch,PieceBatch.checkpoint],success⟩
  have saved : BernsteinSamplerArchive strength maxBirth slots B η next.pieces
      ((step^[ticks]) (s,unread)).2 authority := by
    intro b member
    have split : b = initialPieceBatch (newPiece key parents edges) ∨ b ∈ scan.batches := by
      simpa [advanceFrameReplay,advancePieceBatches,mark,or_comm] using member
    rcases split with rfl | prior
    · have available : next.pieces.slot key < slots+1 := by rw [whereAt]; exact room.trans_le tapeRoom
      have fresh : (⟨next.pieces.slot key,available⟩ : Fin (slots+1)) = ⟨s.machine.nr 59,room.trans_le tapeRoom⟩ :=
        Fin.ext whereAt
      refine ⟨available,actual,?_⟩
      have shiftedHere : ((step^[ticks]) (s,unread)).2 ⟨next.pieces.slot key,available⟩ =
          (fun i => tape ((next.pieces.paused key).history.2.2.length+i)) := by
        rw [shifted,fresh,Function.update_self]
      cases authority with
      | none => exact shiftedHere
      | some predicate =>
        refine ⟨shiftedHere,?_⟩
        change predicate (next.pieces.slot key) strategy tape
        rwa [whereAt]
    · have different : b.start.key ≠ key := by
        first
        | exact logical.create_fresh b prior
        | intro same; exact logical.create_fresh ⟨b,prior,same⟩
      obtain ⟨slotKept,pausedKept⟩ := others b.start.key different
      apply archive.keep b prior slotKept pausedKept
      intro fit
      rw [shifted,Function.update_of_ne]
      · exact congrArg unread (Fin.ext slotKept)
      · intro equal
        have slotEq := congrArg Fin.val equal
        have allocated := (ready.pieces.allocated b prior).2
        dsimp at slotEq
        omega
  obtain ⟨first,firstWork,firstAt⟩ := actual.current_snapshot
  rw [ordinal,Nat.sub_self] at firstAt
  have firstBudget := (successful_child_work_from_birth success firstAt firstAt).1
  rw [firstWork,virtualAt] at firstBudget
  have virtualBound : virtual ≤ nativeRate*(2+parents.length+edges.length) := by
    have virtualLe : (virtual : ℝ) ≤ ((virtual+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ virtual
    have real : (virtual : ℝ) ≤ (nativeRate : ℝ)*(2+parents.length+edges.length) :=
      virtualLe.trans (firstBudget.trans initialBudget)
    exact_mod_cast real
  refine ⟨ticks,next,saved,memory',outputs,graph,work,allocated,arrays,?_,whereAt,ordinal,others,counter,visit,storedInput⟩
  exact scheduler_child_birth_records (scheduler_child_birth_charge charged) virtualBound

set_option maxHeartbeats 1500000 in
private theorem bernsteinReplay_runErase {Authorized : ℕ → Strategy → BucketTape → Prop}
    (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (scan : FrameScanState) (key id : ℕ) (rest : List PieceEdit) (final : List PieceBatch)
    (initial : Bool) (origin : ArithmeticState)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (choose : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread (some Authorized))
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (kept : .remove key ∉ rest) (strengthPos : 1 ≤ strength) (accuracy : 0 < η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (rowFits : maxBirth ≤ 2^bits)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) :
    bernsteinReplay_runEraseSpec (Authorized := Authorized) lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost regs
      callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit
      ε η B G rows S ω s unread scan key id rest final initial origin ready logical archive memory choose
      unique kept strengthPos accuracy tracked rowFits logBase logStride rootStride := by
  unfold bernsteinReplay_runEraseSpec
  intro child P step header replay erase park call support setup reply
  apply bernsteinReplay_erase_certificate (Track := fun state slot ticks childState slotMap pauseMap buffer =>
    SchedulerEraseArrayFrame (3*(limit*maxBirth+1)) ((ready.pieces.buffers key).nr 19) slot s.machine (state ticks).machine ∧
    slotMap = ready.pieces.slot ∧
    (∀ other, other ≠ key → pauseMap other = ready.pieces.paused other) ∧
    (∀ (full : Fin (slots+1) → BucketTape) (seen : Fin (slots+1) → ℕ) (fit : slot < slots+1),
      unreadActivationTapes full seen = unread →
      let select : Fin (slots+1) := ⟨slot,fit⟩
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      count^[ticks] (s,seen) = (state ticks,Function.update seen select
        (seen select+(childState.history.2.2.length-(ready.pieces.paused key).history.2.2.length)))) ∧
    (∀ b ∈ scan.batches, b.start.key = key →
      SchedulerParkedEraseInput child lead.length η b id (ready.pieces.paused key) childState
        (ready.pieces.buffers key) buffer) ∧
    ∃ mount, SchedulerEraseMountTrace P bits regs.length erasePre.length
      (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
      resumePre.length n m T mount slot ε G S ω s ∧
      Nonempty (SchedulerChildVisit P state mount callback lead.length
      (schedulerChildEntry lead.length child child.length) slot ticks
          (schedulerCallbackEnd parkPre.length replayPre.length regs))) ready logical archive memory kept choose unique
  intro b member selected present fit actual stream original authorized
  obtain ⟨⟨before,after,resume,ordered,dispatchRoom⟩,arrays,target,separate,labels,room,outputSpace,metadataPreserved,inputsAbove⟩ := setup b member selected
  have ranks := congrArg FrameScanState.ranks logical.identity
  have stable := archive.output_rows
  have rootFits : 1 < 2^bits := by
    have := memory.allocation
    have := memory.limitFits
    rw [ready.cursor.width] at *
    omega
  let aligned : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan
      (.eraseEdge b.start.key id::rest) s :=
    ⟨by simpa only [selected] using ready.cursor,by simpa only [selected] using ready.remaining,
      ready.table,ready.pieces⟩
  have native := schedulerReplay_liveErase lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost
    regs before after callback gate birth childPC bits floor slots limit maxBirth n m T strength ε η G rows S actual.strategy
    ω actual.tape s unread scan b id rest B aligned (by simpa only [selected] using ranks) (by rwa [selected]) member present
    tracked actual.saved strengthPos
    actual.validBirth actual.unitBirth accuracy actual.unitTape (actual.has_deletion_room present)
    actual.born actual.labels actual.success memory.allocation.2 fit rootFits logBase logStride rootStride
    rowFits actual.capacity stable stream replay erase resume ordered park call support
    arrays target separate labels room outputSpace metadataPreserved inputsAbove
    (by
      dsimp only
      intro mount trace position active live slot inputs
      exact reply b member selected actual authorized mount trace position active live slot inputs)
  obtain ⟨virtual,ticks,next,outputs,graph,work,charge,_,saved,slotsKept,allocation,others,elapsed,published,growth,shrink,
    shifted,frame,arrays,otherArrays,readCounter,parkedInput,visit⟩ := native
  subst key
  refine ⟨ticks,next,outputs,graph,work,saved,slotsKept,allocation,others,published,shifted,frame,arrays,?_,?_⟩
  · change BernsteinDeletionReceipt (aligned.pieces.paused b.start.key)
      (next.pieces.paused b.start.key) (2048*(regs.length+dispatchLimit+1)*(bits+1)^2) ticks
    have time : (next.pieces.paused b.start.key).work-(aligned.pieces.paused b.start.key).work = virtual+1 := by
      rw [elapsed]; omega
    refine ⟨by rw [elapsed]; omega,published,by rw [time]; omega,by rw [time]; exact shrink,?_⟩
    rw [time]
    let base := 2048*(regs.length+dispatchLimit+1)*(bits+1)^2
    have prefixBound : 4*bits+38+((2*before.length+3)+((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13))))) ≤ base := by
      have roomCost := Nat.mul_le_mul_left 2 dispatchRoom
      have dispatchCost := Nat.mul_le_mul_left dispatchLimit (show 2 ≤ 128*(bits+1) by omega)
      have parkCost := Nat.mul_le_mul_left regs.length (show 4*bits+11 ≤ 128*(bits+1) by omega)
      have square : bits+1 ≤ (bits+1)^2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      calc
        _ ≤ 128*(bits+1)+dispatchLimit*(128*(bits+1))+regs.length*(128*(bits+1)) := by omega
        _ = 128*(regs.length+dispatchLimit+1)*(bits+1) := by ring
        _ ≤ base := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) square
    have childBound : 768*(regs.length+1)*(bits+1)^2 ≤ base := by
      dsimp [base]
      gcongr <;> omega
    let gap := max ((aligned.pieces.paused b.start.key).machine.nm 0) ((next.pieces.paused b.start.key).machine.nm 0)-
      min ((aligned.pieces.paused b.start.key).machine.nm 0) ((next.pieces.paused b.start.key).machine.nm 0)
    have total := charge.trans (Nat.add_le_add prefixBound (Nat.mul_le_mul_right (virtual+gap+1) childBound))
    change ticks ≤ base*(virtual+1+1+gap)
    calc
      ticks ≤ base+base*(virtual+gap+1) := total
      _ = _ := by ring
  · refine ⟨?_,slotsKept,?_,?_,?_,?_⟩
    · exact otherArrays
    · exact others
    · intro full seen fit stream
      exact readCounter full seen stream
    · intro other hb keyAt
      have same := List.inj_on_of_nodup_map unique hb member keyAt
      subst other
      exact parkedInput
    · exact visit

set_option maxHeartbeats 800000 in
/-- The replay header and launch handler are consecutive parts of one
installed birth setup. The fresh slot is selected by the incoming allocation
cursor and used by the mounted child. -/
private theorem bernstein59_prepare_installed_birth
    {first : Bool} {origin : ArithmeticState}
    (P replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ)) (gate erase entry childPC bits floor slots n m T limit : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (forbidden : List ℕ)
    (layout : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birthPre.length).map .core++replayPost)
    (launch : P = birthPre++schedulerBirthLaunchCode birthPre.length entry regs++birthPost)
    (ready : SchedulerFrameCursor replayPre.length childPC bits 1 floor rows (.create key parents edges::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (memory : BernsteinReplayMemory first limit origin s.machine) (room : s.machine.nr 59 < limit)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (excludeHeader : ∀ pc ∈ forbidden, pc < replayPre.length ∨
      replayPre.length+(schedulerFrameReplayCode replayPre.length gate erase birthPre.length).length ≤ pc)
    (excludeLaunch : ∀ pc ∈ forbidden, pc < birthPre.length ∨
      birthPre.length+(schedulerBirthLaunchCode birthPre.length entry regs).length ≤ pc) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let headTicks := 4*bits+48
    let header := (step^[headTicks] (s,unread)).1
    let launchTicks := ((regs.length+1)*(4*bits+11)+4)+
      ((12*bits+45)+(7*parents.length+26*edges.length+43))
    RegistersSupported regs (activeChildState header.machine 0) → (true,2000) ∈ regs →
    let ticks := headTicks + launchTicks
    let mounted := (step^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      mounted.machine.pc = entry ∧ mounted.done = false ∧ mounted.machine.halted = false ∧
      mounted.machine.nr 1 = s.machine.nr 59 ∧ mounted.machine.nr 59 = s.machine.nr 59+1 ∧
      ChildInputArrays mounted.machine parents.length edges.length
        (header.machine.rm (header.machine.nr 57)) edges ([],[]) := by
  dsimp only
  let step := bernsteinRoutedStep slots P n m T ε G S
  let headTicks := 4*bits+48
  let head := step^[headTicks] (s,unread)
  let header := head.1
  let launchTicks := ((regs.length+1)*(4*header.machine.nr 2+11)+4)+
    ((12*header.machine.nr 2+45)+(7*header.machine.nr 10+26*header.machine.nr 11+43))
  intro supported seed
  have headerRun := bernsteinReplay_birthHeader_quiet replayPre replayPost gate erase birthPre.length
    childPC bits 1 floor slots n m T ε G S ω rows key parents edges rest s unread forbidden
    ready running clear space excludeHeader
  dsimp only at headerRun
  rw [← layout] at headerRun
  obtain ⟨headerQuiet,shape,headerPC,headerLive,payload,_,headerNat,headerReal,headerWidth,headerFloor,registers⟩ := headerRun
  have headerAlloc := registers 59 (by decide)
  have positive : 0 < header.machine.nr 59 := (Nat.zero_lt_two.trans_le memory.allocation.1).trans_eq headerAlloc.symm
  have fits : header.machine.nr 59 < 2^header.machine.nr 2 := by
    rw [headerAlloc,headerWidth,← ready.width]
    have limitFits := memory.limitFits
    omega
  have freshNat : contextBankView header.machine.nm (header.machine.nr 56) (header.machine.nr 2)
      (header.machine.nr 59) = fun _ => 0 := by
    funext i
    rw [headerNat,headerFloor,headerWidth,headerAlloc,← ready.offset,← ready.width]
    exact (memory.fresh _ room le_rfl i).1
  have freshReal : contextBankView header.machine.rm (header.machine.nr 56) (header.machine.nr 2)
      (header.machine.nr 59) = fun _ => 0 := by
    funext i
    rw [headerReal,headerFloor,headerWidth,headerAlloc,← ready.offset,← ready.width]
    exact (memory.fresh _ room le_rfl i).2
  have base : header.machine.nr 38 = ledgerLogAddress (header.machine.nr 2) (header.machine.nr 56) 0 := by
    rwa [registers 38 (by decide),headerWidth,headerFloor]
  have stride : header.machine.nr 41 = 8*2^header.machine.nr 2 := by
    rwa [registers 41 (by decide),headerWidth]
  have headerRunFlag : header.done = false := (congrArg InteractionState.done shape).trans running
  have launchRun := bernsteinInstalled_birthLaunch_quiet birthPre birthPost entry slots n m T regs
    ε G S ω header unread parents edges forbidden headerPC headerLive headerRunFlag payload positive fits
    freshNat freshReal supported seed base stride excludeLaunch
  dsimp only at launchRun
  rw [← launch] at launchRun
  have tapesEqual : head.2 = unread := (headerQuiet.noread headTicks le_rfl).1
  have headEq : (header,unread) = head := Prod.ext rfl tapesEqual.symm
  rw [headEq] at launchRun
  obtain ⟨launchQuiet,pc,done,live,slot,allocated,input⟩ := launchRun
  have quiet := headerQuiet.append launchQuiet
  have join : step^[headTicks+launchTicks] (s,unread) = step^[launchTicks] head := by
    rw [Nat.add_comm headTicks launchTicks,Function.iterate_add_apply step launchTicks headTicks]
  have scheduled : launchTicks = ((regs.length+1)*(4*bits+11)+4)+
      ((12*bits+45)+(7*parents.length+26*edges.length+43)) := by
    have widthAt : header.machine.nr 2 = bits := headerWidth
    have parentCount : header.machine.nr 10 = parents.length := payload.countParents
    have edgeCount : header.machine.nr 11 = edges.length := payload.countEdges
    simp only [launchTicks,widthAt,parentCount,edgeCount]
  rw [← scheduled]
  change BernsteinQuiet P slots n m T ε G S (s,unread) (headTicks+launchTicks) forbidden ∧ _
  rw [join]
  exact ⟨quiet,pc,done,live,slot.trans headerAlloc,by rw [allocated,headerAlloc],input⟩

set_option maxHeartbeats 900000 in
private theorem bernstein59_birth_on_fresh_tape
    (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ)) {rootCallback callback resume gate erase childPC bits floor slots limit n m T K maxBirth : ℕ}
    {ε η confidence : ℝ} {G rows edges : Graph} {parents : List ℕ} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {full unread : Fin (slots+1) → BucketTape}
    {scan : FrameScanState} {key : ℕ} {rest : List PieceEdit} {final : List PieceBatch}
    {initial : Bool} {origin : ArithmeticState} {time : ℕ}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (logical : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (kept : .remove key ∉ rest) (ηnonneg : 0 ≤ η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arrayRoom : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (room : s.machine.nr 59 < limit) (tapeRoom : limit ≤ slots+1) (rowFits : maxBirth ≤ 2^bits)
    (edgeCount : edges.length ≤ maxBirth) (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (nativeRate : ℕ)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (descriptorBase : s.machine.nr 57 = 8*2^bits) (inputBase : 18*2^bits ≤ s.machine.nr 58) :
    bernstein59BirthSpec lead tail parkPre parkPost replayPre replayPost birthPre birthPost regs
      (rootCallback := rootCallback) (callback := callback) (resume := resume) (gate := gate) (erase := erase)
      (childPC := childPC) (bits := bits) (floor := floor) (slots := slots) (limit := limit) (n := n) (m := m)
      (T := T) (K := K) (maxBirth := maxBirth) (ε := ε) (η := η) (confidence := confidence) (G := G)
      (rows := rows) (edges := edges) (parents := parents) (S := S) (ω := ω) (s := s) (full := full)
      (unread := unread) (scan := scan) (key := key) (rest := rest) (final := final) (initial := initial)
      (origin := origin) (time := time) ready logical memory kept ηnonneg tracked seed arrayRoom room tapeRoom
      rowFits edgeCount valid unit nativeRate logBase logStride rootStride tolerance packed descriptorBase inputBase := by
  unfold bernstein59BirthSpec
  let child := configurableAdditiveProgram 2000 2001
  let P := compiledSchedulerChild lead callback child tail
  let base := capacityBits (max 2 m)
  let strength := K*base^2
  let B := RAMImplementation.sampledTransferBounds strength ((base : ℝ)*confidence)
  let authorized := bernsteinSamplerAuthority P slots rootCallback callback resume n m T ε G S full
  dsimp only
  intro archive bounds initialBudget replay launch park atCallback callbackPast supported coefficient reach quiet clean good
  let slot : Fin (slots+1) := ⟨s.machine.nr 59,room.trans_le tapeRoom⟩
  let strategy := schedulerInducedStrategy slots rootCallback callback resume P n m T ε G S full slot
  have validAuthority : authorized (s.machine.nr 59) strategy (full slot) := ⟨slot.isLt,rfl,rfl⟩
  have stream : unread slot = full slot := by
    first
    | exact reach.fresh_tape slot (by rfl)
    | exact reach.fresh_tape (slot := slot) (by rfl)
  have history := quiet.raw_history ω
  have run := bernsteinReplay_runBirth lead tail parkPre parkPost replayPre replayPost birthPre birthPost
    regs callback gate erase childPC bits floor slots limit n m T strength maxBirth ε η B G rows edges parents
    S strategy ω (full slot) s unread scan key rest final initial origin ready logical archive memory kept bounds
    ηnonneg tracked seed arrayRoom room tapeRoom rowFits validAuthority edgeCount valid unit (clean slot)
    nativeRate initialBudget stream logBase logStride rootStride tolerance packed descriptorBase inputBase
    replay launch park atCallback supported coefficient (by
      dsimp only
      intro pc running live selected arrays
      exact quiet.birth_success reach (slot := slot) (by rfl) (by simp) history valid unit good
        pc running live selected arrays)
  obtain ⟨ticks,next,stored,mem,outputs,graph,work,issued,arrays,cost,whereAt,ordinal,others,counter,⟨visit⟩,storedInput⟩ := run
  have context := visit.toSchedulerPrivateVisit.context_before_callback visit.mountedSlot
  have progressed := reach.advance_child_visit visit quiet callbackPast context slot.isLt
    (by rw [issued]; omega) (by rw [issued]; omega)
  exact ⟨ticks,next,stored,mem,outputs,graph,work,issued,arrays,cost,whereAt,ordinal,others,counter,⟨visit⟩,
    progressed.1,progressed.2,storedInput⟩

set_option maxHeartbeats 900000 in
/-- Install the monitor record at a newborn sampler's first checkpoint.
The draw count comes from the counter returned by the native runner. -/
private theorem bernstein59_observe_birth
    {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s : InteractionState}
    {prior : SchedulerLiveLedger regs before s.machine}
    (observed : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full s prior unread)
    (slot : Fin (slots+1)) (issued : slot.val = s.machine.nr 59)
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback,resume])
    (outsideRoot : hi ≤ decomposition) (outsideSampler : hi ≤ callback)
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (realCallback : visit.index < ticks)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = slot.val)
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (allocated : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59 =
      s.machine.nr 59+1)
    (survivors : ∀ b ∈ after, next.slot b.start.key ≠ slot.val →
      ∃ a ∈ before, next.slot b.start.key = prior.slot a.start.key ∧
        (next.paused b.start.key).history = (prior.paused a.start.key).history)
    (first : ∀ b ∈ after, next.slot b.start.key = slot.val →
      childYieldCount (next.paused b.start.key).history = 1)
    (transcripts : ∀ b ∈ after, next.slot b.start.key = slot.val →
      ∀ i < (next.paused b.start.key).history.2.2.length, full slot i = replayTape (next.paused b.start.key).history i)
    (counter : ∀ b ∈ after, next.slot b.start.key = slot.val →
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition callback n m T ε G S full observed.time).2
      count^[ticks] (s,seen) = (((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1,
        Function.update seen slot (seen slot+(next.paused b.start.key).history.2.2.length))) :
    let out := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    ∃ later : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full out.1 next out.2,
      later.time = ticks+observed.time := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let monitor := bernsteinMonitorAt P slots decomposition callback n m T ε G S full
  have virgin := observed.fresh slot (by rw [issued])
  have scoping := visit.monitorScope slot setup rootBefore nativeBefore returnBefore returns nativeContext
  have atMount := setup.monitor_ordinal (decomposition := decomposition) (piece := callback)
    observed.position (by simp) (by simp)
  have mountCount : (monitor (mount+observed.time)).1.2 slot = 0 := by
    have before : (monitor observed.time).1.2 slot = 0 := by
      simpa [childYieldCount,countRecordedYields] using virgin.ordinal
    exact (congrFun atMount slot).trans before
  have increment := visit.toSchedulerPrivateVisit.absolute_count observed.position.reached
    (Or.inr outsideRoot) (Or.inr outsideSampler) (Or.inr rfl)
  let ci := visit.index+1
  let left := ticks-ci
  let paused := step^[ci] (s,unread)
  have callbackPosition := observed.position.extend (ticks := ci) (next := paused) rfl
  have one : (monitor (ci+observed.time)).1.2 slot = 1 := by
    have increased := congrFun increment slot
    simp only [Function.update_self] at increased
    change (monitor (ci+observed.time)).1.2 slot = (monitor (mount+observed.time)).1.2 slot+1 at increased
    rwa [mountCount,Nat.zero_add] at increased
  have unfoldTail (i : ℕ) : step^[i] paused = step^[i+ci] (s,unread) := by
    rw [Function.iterate_add_apply]
  have quietTail (i : ℕ) (bound : i < left) :
      let q := (step^[i] paused).1
      q ∉ schedulerPauseEvent decomposition callback ∧ q ∉ schedulerDrawStates P := by
    have before : i+ci < ticks := by dsimp [ci,left]; omega
    have after : visit.index < i+ci := by dsimp [ci]; omega
    obtain ⟨low,_,noDraw,strict⟩ := visit.callbackWindow (i+ci) after.le before
    dsimp only
    rw [unfoldTail]
    refine ⟨?_,noDraw⟩
    intro event
    change _ = decomposition ∨ _ = callback at event
    exact event.elim (ne_of_gt (rootBefore.trans_le low)) (ne_of_gt (strict returns after))
  have sameAfter := bernsteinMonitor_slot_inactive slot callbackPosition (ticks := left) (by
    dsimp only
    intro i bound event
    exact (event.elim (quietTail i bound).1 (quietTail i bound).2).elim)
  have frames : left+(ci+observed.time) = ticks+observed.time := by dsimp [left,ci]; omega
  have neverDelivered : ∀ i < left, (step^[i] paused).1 ∉ schedulerLiveEntry slots resume slot := by
    intro i bound entry
    rw [unfoldTail] at entry
    exact scoping.2 (i+ci) (by dsimp [left,ci] at bound ⊢; omega) entry.2.2.1
  refine observed.private_step_at slot next survivors ?_ (by rw [allocated]; omega)
    (by rw [allocated,issued]; omega) scoping.1
  intro b member selected
  let history := (next.paused b.start.key).history
  have finalOrdinal : (monitor (left+(ci+observed.time))).1.2 slot = childYieldCount history := by
    exact sameAfter.1.trans (one.trans (first b member selected).symm)
  have freshDraws : (monitor observed.time).2 slot = 0 := by simpa using virgin.draws
  have counted := bernsteinMonitor_advance_counter observed.position (counter b member selected)
  have finalDraws : (monitor (left+(ci+observed.time))).2 slot = history.2.2.length := by
    rw [frames]
    simpa only [monitor,Function.update_self,freshDraws,Nat.zero_add] using congrFun counted slot
  have clock : ci+observed.time = visit.index+observed.time+1 := by dsimp [ci]; omega
  have increased : (monitor (visit.index+observed.time)).1.2 slot < childYieldCount history := by
    have atEvent := observed.position.extend (ticks := visit.index)
      (next := step^[visit.index] (s,unread)) rfl
    have grew := bernsteinMonitor_callback_step (decomposition := decomposition) (piece := callback)
      atEvent (Or.inr visit.callbackPC) visit.callbackSlot
    change (monitor (visit.index+observed.time+1)).1.2 slot =
      (monitor (visit.index+observed.time)).1.2 slot+1 at grew
    have equals : (monitor (ci+observed.time)).1.2 slot = childYieldCount history :=
      one.trans (first b member selected).symm
    rw [clock,grew] at equals
    rw [← equals]
    exact Nat.lt_succ_self _
  rw [clock] at callbackPosition finalOrdinal finalDraws frames
  have renewed := BernsteinSlotObservation.renew (parked := left) (s := paused.1) (unread := paused.2)
    (slot := slot) (history := history) (callback := visit.index+observed.time) callbackPosition
    increased finalOrdinal finalDraws
    (transcripts b member selected) neverDelivered
  rwa [frames] at renewed

set_option maxHeartbeats 900000 in
private theorem bernstein59_erase_delivered
    (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) {rootCallback callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit : ℕ}
    {ε η : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {full unread : Fin (slots+1) → BucketTape}
    {scan : FrameScanState} {key id : ℕ} {rest : List PieceEdit} {final : List PieceBatch}
    {initial : Bool} {origin : ArithmeticState}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (kept : .remove key ∉ rest) (strengthPos : 1 ≤ strength) (accuracy : 0 < η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (rowFits : maxBirth ≤ 2^bits)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) :
    bernstein59EraseSpec lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost regs
      (rootCallback := rootCallback) (callback := callback) (gate := gate) (birth := birth) (childPC := childPC)
      (bits := bits) (floor := floor) (slots := slots) (limit := limit) (n := n) (m := m) (T := T)
      (strength := strength) (maxBirth := maxBirth) (dispatchLimit := dispatchLimit) (ε := ε) (η := η) (B := B)
      (G := G) (rows := rows) (S := S) (ω := ω) (s := s) (full := full) (unread := unread)
      (scan := scan) (key := key) (id := id) (rest := rest) (final := final) (initial := initial) (origin := origin)
      ready logical memory unique kept strengthPos accuracy tracked rowFits logBase logStride rootStride := by
  unfold bernstein59EraseSpec
  dsimp only
  intro archive replay erase park callbackAt supports buffers anchors
  apply bernsteinReplay_runErase lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost
    regs callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit ε η B
    G rows S ω s unread scan key id rest final initial origin ready logical archive.forget_authority memory archive
    unique kept strengthPos accuracy tracked rowFits logBase logStride rootStride
    replay erase park callbackAt supports buffers
  intro b inB sameKey actual authorized
  dsimp only
  intro mount trace pc running live selected arrays
  obtain ⟨fits,strategy,_⟩ := authorized
  let slot : Fin (slots+1) := ⟨ready.pieces.slot b.start.key,fits⟩
  obtain ⟨time,anchor⟩ := anchors b inB sameKey slot rfl mount trace
  rw [strategy]
  exact anchor.delivers ω (Or.inl ⟨rfl,rfl⟩) pc running live selected arrays

/-- Move the selected sampler's parked observation to its next callback.
The native run supplies the draw-count increment and the retained tape. -/
private theorem BernsteinSlotObservation.after_erase
    {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {selected : Fin (slots+1)} {before after : History}
    (observed : BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      selected before time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback])
    (outsideRoot : decomposition < lo ∨ hi ≤ decomposition)
    (outsideCallback : callback < lo ∨ hi ≤ callback)
    (rootBefore : decomposition < callback) (beforeResume : endAt ≤ resume)
    (processed : visit.index < ticks)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (ordinal : childYieldCount after = childYieldCount before+1)
    (moreDraws : before.2.2.length ≤ after.2.2.length)
    (transcript : ∀ i < after.2.2.length, full selected i = replayTape after i)
    (counter : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition callback n m T ε G S full time).2
      count^[ticks] (s,seen) =
        (((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1,
          Function.update seen selected (seen selected+(after.2.2.length-before.2.2.length)))) :
    BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      selected after (ticks+time) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let monitor := bernsteinMonitorAt P slots decomposition callback n m T ε G S full
  let resumed := visit.index+1
  let left := ticks-resumed
  let committed := step^[resumed] (s,unread)
  have atCommit := position.extend (ticks := resumed) (next := committed) rfl
  have reach := position.extend (ticks := visit.index) (next := step^[visit.index] (s,unread)) rfl
  have hMount := congrFun (setup.monitor_ordinal (decomposition := decomposition) (piece := callback)
    position (by simp) (by simp)) selected
  have atMount : (monitor (mount+time)).1.2 selected = childYieldCount before := hMount.trans observed.ordinal
  have increased := congrFun (visit.toSchedulerPrivateVisit.absolute_count position.reached
    outsideRoot outsideCallback (Or.inr rfl)) selected
  have successor : (monitor (resumed+time)).1.2 selected = childYieldCount after := by
    simpa only [resumed,monitor,Function.update_self,atMount,ordinal] using increased
  have stepCount := bernsteinMonitor_callback_step (decomposition := decomposition) (piece := callback)
    reach (Or.inr visit.callbackPC) visit.callbackSlot
  have callbackClock : resumed+time = visit.index+time+1 := by dsimp [resumed]; omega
  have past : (monitor (visit.index+time)).1.2 selected < childYieldCount after := by
    change (monitor (visit.index+time+1)).1.2 selected =
      (monitor (visit.index+time)).1.2 selected+1 at stepCount
    rw [callbackClock,stepCount] at successor
    rw [← successor]
    exact Nat.lt_succ_self _
  have shift (i : ℕ) : step^[i] committed = step^[i+resumed] (s,unread) := by
    rw [Function.iterate_add_apply]
  have noPause (i : ℕ) (bound : i < left) : (step^[i] committed).1 ∉ schedulerPauseEvent decomposition callback := by
    rw [shift]
    have later : visit.index < i+resumed := by dsimp [resumed]; omega
    have within : i+resumed < ticks := by dsimp [left,resumed] at *; omega
    obtain ⟨low,_,_,strict⟩ := visit.callbackWindow (i+resumed) later.le within
    have high : callback < (step^[i+resumed] (s,unread)).1.machine.pc := strict returns later
    intro seen
    change (step^[i+resumed] (s,unread)).1.machine.pc = decomposition ∨
      (step^[i+resumed] (s,unread)).1.machine.pc = callback at seen
    exact seen.elim (ne_of_gt (rootBefore.trans high)) (ne_of_gt high)
  have noDelivery (i : ℕ) (bound : i < left) :
      (step^[i] committed).1 ∉ schedulerLiveEntry slots resume selected := by
    rw [shift]
    have within : i+resumed < ticks := by dsimp [left,resumed] at *; omega
    have later : visit.index ≤ i+resumed := by dsimp [resumed]; omega
    have high : (step^[i+resumed] (s,unread)).1.machine.pc < endAt :=
      (visit.callbackWindow (i+resumed) later within).2.1
    intro seen
    exact (ne_of_lt (high.trans_le beforeResume)) seen.2.2.1
  have still := congrFun (bernsteinMonitor_no_callbacks atCommit noPause) selected
  have readCount := congrFun (bernsteinMonitor_advance_counter position counter) selected
  have finalDraws : (monitor (ticks+time)).2 selected = after.2.2.length := by
    simpa only [monitor,Function.update_self,observed.draws,Nat.add_sub_of_le moreDraws] using readCount
  have finish : left+(resumed+time) = ticks+time := by dsimp [left,resumed]; omega
  have finalOrdinal : (monitor (left+(resumed+time))).1.2 selected = childYieldCount after :=
    still.trans successor
  rw [callbackClock] at atCommit finalOrdinal finish
  have renewed := BernsteinSlotObservation.renew (parked := left) (callback := visit.index+time)
    (s := committed.1) (unread := committed.2) (slot := selected) (history := after)
    atCommit past finalOrdinal (by rwa [finish]) transcript noDelivery
  rwa [finish] at renewed

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction



theorem solution :
  (∀ (P : OnlineProgram) (slots entry decompCallback pieceCallback resume K n m T : ℕ)
    (ε confidence η : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (time : ℕ)
    (mounted : InteractionState) (parents : List ℕ) (edges : Graph)
    (reached : ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1 = mounted)
    (active : mounted ∈ schedulerLiveEntry slots entry slot)
    (first : ∀ i < time,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1 ∉
        schedulerLiveEntry slots entry slot)
    (fresh : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot)
    (input : ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]))
    (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (good : full ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P ε confidence η G S slot),
    let bits := capacityBits (max 2 m)
    let native := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram native) (RAMImplementation.sampledTransferBounds native ((bits : ℝ)*confidence))
      parents.length edges.length 0 edges.length η edges true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S full slot)
      (fun live output => opNorm (laplacian parents.length output-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) (full slot)) ∧
  (∀ {P : OnlineProgram} {slots entry decompCallback pieceCallback resume K n m T : ℕ}
    {ε confidence η : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {time : ℕ} {mounted : InteractionState}
    {parents : List ℕ} {edges : Graph}
    (position : ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1 = mounted)
    (arrived : mounted ∈ schedulerLiveEntry slots entry slot)
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (input : ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]))
    (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (success : ∀ u, full ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T
      P ε confidence η G S u),
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram strength) (RAMImplementation.sampledTransferBounds strength ((bits : ℝ)*confidence))
      parents.length edges.length 0 edges.length η edges true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S full slot)
      (fun live output => opNorm (laplacian parents.length output-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) (full slot)) ∧
  (∀ {P : OnlineProgram} {slots entry rootCallback childCallback resume K n m T time ticks : ℕ}
    {ε confidence η : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {forbidden : List ℕ}
    {parents : List ℕ} {edges : Graph}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (fresh : s.machine.nr 59 ≤ slot.val)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : entry ∈ forbidden)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (good : ∀ u, full ∉ bernsteinChildBad slots entry rootCallback childCallback resume K
      n m T P ε confidence η G S u),
    let mounted := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    mounted.machine.pc = entry → mounted.done = false → mounted.machine.halted = false →
    mounted.machine.nr 1 = slot.val → ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]) →
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram strength) (RAMImplementation.sampledTransferBounds strength ((bits : ℝ)*confidence))
      parents.length edges.length 0 edges.length η edges true
      (schedulerInducedStrategy slots rootCallback childCallback resume P n m T ε G S full slot)
      (fun live output => opNorm (laplacian parents.length output-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) (full slot)) ∧
  (∀ {callbackRate : ℕ} {Authorized : ℕ → Strategy → BucketTape → Prop}
    {Track : (ℕ → InteractionState) → ℕ → ℕ → InteractionState →
      (ℕ → ℕ) → (ℕ → InteractionState) → ArithmeticState → Prop}
    {P replayPre : OnlineProgram} {regs : List (Bool × ℕ)}
    {childPC bits floor slots limit n m T strength maxBirth key id : ℕ} {ε η : ℝ} {B : ResourceBounds}
    {G rows : Graph} {S : Strategy} {s : InteractionState}
    {unread : Fin (slots+1) → BucketTape} {scan : FrameScanState} {rest : List PieceEdit}
    {origin : ArithmeticState} {initial : Bool} {final : List PieceBatch}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (stillLive : .remove key ∉ rest)
    (choose : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread (some Authorized))
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (execute : ∀ b ∈ scan.batches, ∀ selected : b.start.key = key,
      (∃ e ∈ b.checkpoint.live, e.id = id) → ∀ fit : ready.pieces.slot b.start.key < slots+1,
      ∀ actual : BernsteinLiveSampler strength maxBirth B η b (ready.pieces.paused b.start.key),
      unread ⟨ready.pieces.slot b.start.key,fit⟩ = (fun i =>
        actual.tape ((ready.pieces.paused b.start.key).history.2.2.length+i)) →
      let original : PieceEdit := .eraseEdge b.start.key id
      Authorized (ready.pieces.slot b.start.key) actual.strategy actual.tape →
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan original) rest t.1,
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+ticks ∧
        Nonempty (SchedulerSamplerCheckpoint strength η {b with erasedRev := id::b.erasedRev}
          actual.strategy actual.tape (next.pieces.paused b.start.key)) ∧
        next.pieces.slot = ready.pieces.slot ∧ t.1.machine.nr 59 = s.machine.nr 59 ∧
        (∀ other, other ≠ b.start.key → next.pieces.paused other = ready.pieces.paused other) ∧
        (next.pieces.paused b.start.key).outputs.length = (ready.pieces.paused b.start.key).outputs.length+1 ∧
        t.2 = Function.update unread ⟨ready.pieces.slot b.start.key,fit⟩
          (fun i => actual.tape ((next.pieces.paused b.start.key).history.2.2.length+i)) ∧
        SchedulerPrivateTransition s.machine t.1.machine (ready.pieces.slot b.start.key) ∧
        SchedulerPrivateArrays (3*(limit*maxBirth+1)) ((ready.pieces.buffers b.start.key).nr 19)
          (ready.pieces.slot b.start.key) s.machine t.1.machine ∧
        BernsteinDeletionReceipt (ready.pieces.paused b.start.key) (next.pieces.paused b.start.key) callbackRate ticks ∧
        Track (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1) (ready.pieces.slot b.start.key) ticks (next.pieces.paused b.start.key) next.pieces.slot next.pieces.paused (next.pieces.buffers b.start.key)),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan (.eraseEdge key id)) rest t.1,
        BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 (some Authorized) ∧
        BernsteinReplayMemory initial limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.work = s.work+ticks ∧ t.1.machine.nr 59 = s.machine.nr 59 ∧
          SchedulerPrivateArrays (3*(limit*maxBirth+1)) ((ready.pieces.buffers key).nr 19)
            (ready.pieces.slot key) s.machine t.1.machine ∧
          BernsteinDeletionReceipt (ready.pieces.paused key) (next.pieces.paused key) callbackRate ticks ∧
          Track (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1) (ready.pieces.slot key) ticks (next.pieces.paused key) next.pieces.slot next.pieces.paused (next.pieces.buffers key)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (callback gate erase childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows edges : Graph) (parents : List ℕ)
    (S strategy : Strategy) (ω tape : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (scan : FrameScanState) (key : ℕ) (rest : List PieceEdit) (final : List PieceBatch)
    (initial : Bool) (origin : ArithmeticState)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (logical : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread authority)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (kept : .remove key ∉ rest) (bounds : PositiveBounds B) (ηnonneg : 0 ≤ η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arrayRoom : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (room : s.machine.nr 59 < limit) (tapeRoom : limit ≤ slots+1) (rowFits : maxBirth ≤ 2^bits)
    (authorized : match authority with
      | none => True
      | some valid => valid (s.machine.nr 59) strategy tape)
    (edgeCount : edges.length ≤ maxBirth)
    (validBirth : ValidGraph parents.length edges) (unitBirth : UnweightedInput edges)
    (unitTape : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (nativeRate : ℕ)
    (initialBudget : initBudget B parents.length edges.length η ≤ (nativeRate : ℝ)*(2+parents.length+edges.length))
    (stream : unread ⟨s.machine.nr 59,room.trans_le tapeRoom⟩ = tape)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (descriptorBase : s.machine.nr 57 = 8*2^bits) (inputBase : 18*2^bits ≤ s.machine.nr 58),
    bernsteinReplay_runBirthSpec (authority := authority) lead tail parkPre parkPost replayPre replayPost birthPre birthPost regs
      callback gate erase childPC bits floor slots limit n m T strength maxBirth ε η B G rows edges parents
      S strategy ω tape s unread scan key rest final initial origin ready logical archive memory kept bounds ηnonneg
      tracked seed arrayRoom room tapeRoom rowFits authorized edgeCount validBirth unitBirth unitTape nativeRate
      initialBudget stream logBase logStride rootStride tolerance packed descriptorBase inputBase) ∧
  (∀ {Authorized : ℕ → Strategy → BucketTape → Prop}
    (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (scan : FrameScanState) (key id : ℕ) (rest : List PieceEdit) (final : List PieceBatch)
    (initial : Bool) (origin : ArithmeticState)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (choose : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread (some Authorized))
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (kept : .remove key ∉ rest) (strengthPos : 1 ≤ strength) (accuracy : 0 < η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (rowFits : maxBirth ≤ 2^bits)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits),
    bernsteinReplay_runEraseSpec (Authorized := Authorized) lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost regs
      callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit
      ε η B G rows S ω s unread scan key id rest final initial origin ready logical archive memory choose
      unique kept strengthPos accuracy tracked rowFits logBase logStride rootStride) ∧
  (∀ {first : Bool} {origin : ArithmeticState}
    (P replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ)) (gate erase entry childPC bits floor slots n m T limit : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (forbidden : List ℕ)
    (layout : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birthPre.length).map .core++replayPost)
    (launch : P = birthPre++schedulerBirthLaunchCode birthPre.length entry regs++birthPost)
    (ready : SchedulerFrameCursor replayPre.length childPC bits 1 floor rows (.create key parents edges::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (memory : BernsteinReplayMemory first limit origin s.machine) (room : s.machine.nr 59 < limit)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (excludeHeader : ∀ pc ∈ forbidden, pc < replayPre.length ∨
      replayPre.length+(schedulerFrameReplayCode replayPre.length gate erase birthPre.length).length ≤ pc)
    (excludeLaunch : ∀ pc ∈ forbidden, pc < birthPre.length ∨
      birthPre.length+(schedulerBirthLaunchCode birthPre.length entry regs).length ≤ pc),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let headTicks := 4*bits+48
    let header := (step^[headTicks] (s,unread)).1
    let launchTicks := ((regs.length+1)*(4*bits+11)+4)+
      ((12*bits+45)+(7*parents.length+26*edges.length+43))
    RegistersSupported regs (activeChildState header.machine 0) → (true,2000) ∈ regs →
    let ticks := headTicks + launchTicks
    let mounted := (step^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      mounted.machine.pc = entry ∧ mounted.done = false ∧ mounted.machine.halted = false ∧
      mounted.machine.nr 1 = s.machine.nr 59 ∧ mounted.machine.nr 59 = s.machine.nr 59+1 ∧
      ChildInputArrays mounted.machine parents.length edges.length
        (header.machine.rm (header.machine.nr 57)) edges ([],[])) ∧
  (∀ (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ)) {rootCallback callback resume gate erase childPC bits floor slots limit n m T K maxBirth : ℕ}
    {ε η confidence : ℝ} {G rows edges : Graph} {parents : List ℕ} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {full unread : Fin (slots+1) → BucketTape}
    {scan : FrameScanState} {key : ℕ} {rest : List PieceEdit} {final : List PieceBatch}
    {initial : Bool} {origin : ArithmeticState} {time : ℕ}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (logical : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (kept : .remove key ∉ rest) (ηnonneg : 0 ≤ η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arrayRoom : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (room : s.machine.nr 59 < limit) (tapeRoom : limit ≤ slots+1) (rowFits : maxBirth ≤ 2^bits)
    (edgeCount : edges.length ≤ maxBirth) (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (nativeRate : ℕ)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (descriptorBase : s.machine.nr 57 = 8*2^bits) (inputBase : 18*2^bits ≤ s.machine.nr 58),
    bernstein59BirthSpec lead tail parkPre parkPost replayPre replayPost birthPre birthPost regs
      (rootCallback := rootCallback) (callback := callback) (resume := resume) (gate := gate) (erase := erase)
      (childPC := childPC) (bits := bits) (floor := floor) (slots := slots) (limit := limit) (n := n) (m := m)
      (T := T) (K := K) (maxBirth := maxBirth) (ε := ε) (η := η) (confidence := confidence) (G := G)
      (rows := rows) (edges := edges) (parents := parents) (S := S) (ω := ω) (s := s) (full := full)
      (unread := unread) (scan := scan) (key := key) (rest := rest) (final := final) (initial := initial)
      (origin := origin) (time := time) ready logical memory kept ηnonneg tracked seed arrayRoom room tapeRoom
      rowFits edgeCount valid unit nativeRate logBase logStride rootStride tolerance packed descriptorBase inputBase) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s : InteractionState}
    {prior : SchedulerLiveLedger regs before s.machine}
    (observed : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full s prior unread)
    (slot : Fin (slots+1)) (issued : slot.val = s.machine.nr 59)
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback,resume])
    (outsideRoot : hi ≤ decomposition) (outsideSampler : hi ≤ callback)
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (realCallback : visit.index < ticks)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = slot.val)
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (allocated : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59 =
      s.machine.nr 59+1)
    (survivors : ∀ b ∈ after, next.slot b.start.key ≠ slot.val →
      ∃ a ∈ before, next.slot b.start.key = prior.slot a.start.key ∧
        (next.paused b.start.key).history = (prior.paused a.start.key).history)
    (first : ∀ b ∈ after, next.slot b.start.key = slot.val →
      childYieldCount (next.paused b.start.key).history = 1)
    (transcripts : ∀ b ∈ after, next.slot b.start.key = slot.val →
      ∀ i < (next.paused b.start.key).history.2.2.length, full slot i = replayTape (next.paused b.start.key).history i)
    (counter : ∀ b ∈ after, next.slot b.start.key = slot.val →
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition callback n m T ε G S full observed.time).2
      count^[ticks] (s,seen) = (((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1,
        Function.update seen slot (seen slot+(next.paused b.start.key).history.2.2.length))),
    let out := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    ∃ later : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full out.1 next out.2,
      later.time = ticks+observed.time) ∧
  (∀ (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) {rootCallback callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit : ℕ}
    {ε η : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {full unread : Fin (slots+1) → BucketTape}
    {scan : FrameScanState} {key id : ℕ} {rest : List PieceEdit} {final : List PieceBatch}
    {initial : Bool} {origin : ArithmeticState}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (kept : .remove key ∉ rest) (strengthPos : 1 ≤ strength) (accuracy : 0 < η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (rowFits : maxBirth ≤ 2^bits)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits),
    bernstein59EraseSpec lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost regs
      (rootCallback := rootCallback) (callback := callback) (gate := gate) (birth := birth) (childPC := childPC)
      (bits := bits) (floor := floor) (slots := slots) (limit := limit) (n := n) (m := m) (T := T)
      (strength := strength) (maxBirth := maxBirth) (dispatchLimit := dispatchLimit) (ε := ε) (η := η) (B := B)
      (G := G) (rows := rows) (S := S) (ω := ω) (s := s) (full := full) (unread := unread)
      (scan := scan) (key := key) (id := id) (rest := rest) (final := final) (initial := initial) (origin := origin)
      ready logical memory unique kept strengthPos accuracy tracked rowFits logBase logStride rootStride) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {selected : Fin (slots+1)} {before after : History}
    (observed : BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      selected before time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback])
    (outsideRoot : decomposition < lo ∨ hi ≤ decomposition)
    (outsideCallback : callback < lo ∨ hi ≤ callback)
    (rootBefore : decomposition < callback) (beforeResume : endAt ≤ resume)
    (processed : visit.index < ticks)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (ordinal : childYieldCount after = childYieldCount before+1)
    (moreDraws : before.2.2.length ≤ after.2.2.length)
    (transcript : ∀ i < after.2.2.length, full selected i = replayTape after i)
    (counter : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition callback n m T ε G S full time).2
      count^[ticks] (s,seen) =
        (((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1,
          Function.update seen selected (seen selected+(after.2.2.length-before.2.2.length)))),
    BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      selected after (ticks+time)) :=
  ⟨@bernsteinFreshChild_success,
    @bernsteinFreshChild_success_atMount,
    @BernsteinQuiet.birth_success,
    @bernsteinReplay_erase_certificate,
    @bernsteinReplay_runBirth,
    @bernsteinReplay_runErase,
    @bernstein59_prepare_installed_birth,
    @bernstein59_birth_on_fresh_tape,
    @bernstein59_observe_birth,
    @bernstein59_erase_delivered,
    @BernsteinSlotObservation.after_erase⟩

#print axioms solution
