-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_public_update_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T07:29:39.367065+00:00
-- url     : https://prove2.me/submissions/a8a7f717-4c19-4937-894a-393cdc0d9d08

import Definitions.hex_75.hex_d0.Def_AdaptiveRefresh_Main_Reduction_SchedulerPublicUpdate
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_4d.hex_09.Thm_AdaptiveRefresh_Main_Reduction_scheduler_decomposer_input_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem publicUpdateImported_deliver_empty_message : (∀ (n m b : ℕ) (dec : Bool) (G : Graph),
    deliver n m b dec G ([], []) = none) :=
  scheduler_yield_guard_specifications.1

private theorem publicUpdateImported_onlineStep_eq_resume_pausedYield : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    resumeYield n m b T dec paused (S paused.history) =
      onlineStep P n m b T ε G dec S ω s) :=
  scheduler_yield_guard_specifications.2.1

private theorem publicUpdateImported_pausedYield_visible_frame : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.1

private theorem publicUpdateImported_resumeYield_no_charge : (∀ (n m b T : ℕ) (dec : Bool)
    (paused : InteractionState) (msg : EncodedUpdate),
    let resumed := resumeYield n m b T dec paused msg
    resumed.work = paused.work ∧ resumed.outputs = paused.outputs ∧
      resumed.history.2.2 = paused.history.2.2 ∧ resumed.machine = paused.machine) :=
  scheduler_yield_guard_specifications.2.2.2.1

private theorem publicUpdateImported_unweightedUpdateGuard_stops : (∀ (pre post : OnlineProgram) (continuation n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    (id u v : ℕ) (w : ℝ) (msg : s.message = ([0,id,u,v],[w])) (nonunit : w ≠ 1),
    let P := pre ++ unweightedUpdateGuard pre.length continuation ++ post
    let ticks := if w ≤ 1 then 8 else 7
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t.machine.halted = true ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.history.2.2 = s.history.2.2) :=
  scheduler_decomposer_input_specifications.1

private theorem publicUpdateImported_unweightedUpdateGuard_accepts : (∀ (P pre post : OnlineProgram) (continuation n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (layout : P = pre ++ unweightedUpdateGuard pre.length continuation ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = (if add then ([0,id,u,v],[1]) else ([1,id],[]))),
    let ticks := if add then 7 else 3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = continuation ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 8 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 13 → j ≠ 14 → t.machine.rr j = s.machine.rr j)) :=
  scheduler_decomposer_input_specifications.2.1

private theorem publicUpdateImported_copyDecomposerNat_correct : (∀ (pre post : OnlineProgram) (update : Bool)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (count : ℕ) (hp : s.machine.pc = pre.length)
    (hl : s.machine.halted = false) (hd : s.done = false)
    (remaining : s.machine.nr 11 = count) (zero : s.machine.nr 8 = 0) (one : s.machine.nr 9 = 1),
    let P := pre ++ copyDecomposerNatCode pre.length update ++ post
    let t := (onlineStep P n m b T ε G dec S ω)^[7*count+1] s
    let source := if update then s.message.1 else initialNatInput n m G
    let start := s.machine.nr 10
    let dst := s.machine.nr 12
    t = {s with machine := t.machine, work := s.work+7*count+1} ∧
      t.machine.pc = pre.length+7 ∧ t.machine.halted = false ∧ t.machine.rm = s.machine.rm ∧
      t.machine.rr = s.machine.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
      ∀ i, t.machine.nm i =
        if dst ≤ i ∧ i < dst+count then source[start+(i-dst)]?.getD 0 else s.machine.nm i) :=
  scheduler_decomposer_input_specifications.2.2.1

private theorem publicUpdateImported_schedulerRouted_of_no_draw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem weightedDeliver_valid {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (hg : ValidGraph n G) (hm : G.length ≤ m) (h : deliver n m r false G msg = some G') :
    ValidGraph n G' ∧ G'.length ≤ m := by
  classical
  unfold deliver at h
  split at h
  · dsimp only at h
    split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      exact ⟨ok.2.1, ok.2.2.1⟩
    · contradiction
  · split at h
    · obtain rfl := Option.some.inj h
      refine ⟨⟨?_, fun e he => hg.2 e (List.mem_of_mem_filter he)⟩,
        (List.length_filter_le _ _).trans hm⟩
      exact ((List.filter_sublist (l := G)).map Edge.id).nodup hg.1
    · contradiction
  · contradiction

private theorem weightedDeliver_cases {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m r false G msg = some G') :
    (∃ e : Edge, msg = ([0,e.id,e.u,e.v],[e.weight]) ∧ G' = G ++ [e]) ∨
      (∃ id, msg = ([1,id],[]) ∧ (∃ e ∈ G, e.id = id) ∧
        G' = G.filter (fun e => e.id ≠ id)) := by
  classical
  unfold deliver at h
  split at h
  · dsimp only at h
    split at h
    · rename_i id u v w _
      exact Or.inl ⟨⟨id,u,v,w⟩,rfl,(Option.some.inj h).symm⟩
    · contradiction
  · split at h
    · rename_i id he
      exact Or.inr ⟨id,rfl,he,(Option.some.inj h).symm⟩
    · contradiction
  · contradiction

private theorem administrative_work {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}) :
    t = {s with machine := t.machine,work := s.work+(b+a)} := by
  calc
    t = {u with machine := t.machine,work := u.work+b} := second
    _ = _ := by rw [first]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem schedulerPublishCode_entry (base resume : ℕ) (regs : List (Bool × ℕ)) :
    (schedulerPublishCode base resume regs)[0]? = some .yield := rfl

private theorem schedulerPublishCode_snapshot (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (resume n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false) :
    let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
    let t := onlineStep P n m 0 T ε G false S ω s
    t.outputs = s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] ∧
    t.work = s.work+1 ∧ t.history.2.2 = s.history.2.2 := by
  let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
  have fetch : P[s.machine.pc]? = some .yield := by
    rw [hp]
    unfold P
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,
      List.getElem?_append_left (by simp [schedulerPublishCode]),schedulerPublishCode_entry]
  let paused := pausedYield P n m 0 T ε G false ω s
  have resumed := publicUpdateImported_onlineStep_eq_resume_pausedYield (S := S) (ω := ω) (b := 0) (T := T)
    (n := n) (m := m) (ε := ε) (G := G) (dec := false) running live fetch
  have frame := publicUpdateImported_pausedYield_visible_frame (ω := ω) (b := 0) (T := T)
    (n := n) (m := m) (ε := ε) (G := G) (dec := false) running live fetch
  obtain ⟨work,outputs,tape,_⟩ := publicUpdateImported_resumeYield_no_charge n m 0 T false paused (S paused.history)
  change resumeYield n m 0 T false paused (S paused.history) = onlineStep P n m 0 T ε G false S ω s at resumed
  rw [resumed] at work outputs tape
  exact ⟨outputs.trans frame.1,work.trans frame.2.2.1,tape.trans frame.2.2.2.2⟩

private theorem schedulerPublishCode_postState (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (resume n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false) :
    let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
    let t := onlineStep P n m 0 T ε G false S ω s
    let reply := S (pausedYield P n m 0 T ε G false ω s).history
    t.machine = {s.machine with pc := pre.length+1} ∧
      (t.done = false → t.message = reply ∧ deliver n m 0 false s.G reply = some t.G) := by
  let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
  have fetch : P[s.machine.pc]? = some .yield := by
    rw [pc]
    unfold P
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,
      List.getElem?_append_left (by simp [schedulerPublishCode]),schedulerPublishCode_entry]
  let paused := pausedYield P n m 0 T ε G false ω s
  let reply := S paused.history
  have state : onlineStep P n m 0 T ε G false S ω s = resumeYield n m 0 T false paused reply :=
    (publicUpdateImported_onlineStep_eq_resume_pausedYield (S := S) (ω := ω) running live fetch).symm
  dsimp only
  rw [state]
  have pausedMachine : paused.machine = {s.machine with pc := pre.length+1} := by
    have placedFetch : P[pre.length]? = some .yield := by rwa [← pc]
    simp [paused,pausedYield,onlineStep,running,live,fetch,placedFetch,pc,publicUpdateImported_deliver_empty_message]
  have visible := publicUpdateImported_pausedYield_visible_frame (ω := ω) (b := 0) (T := T)
    (n := n) (m := m) (ε := ε) (G := G) (dec := false) running live fetch
  refine ⟨(publicUpdateImported_resumeYield_no_charge n m 0 T false paused reply).2.2.2.trans pausedMachine,?_⟩
  change (resumeYield n m 0 T false paused reply).done = false → _
  unfold resumeYield
  split
  · simp [show paused.done = true from visible.2.2.2.1]
  · split
    · simp [show paused.done = true from visible.2.2.2.1]
    · rename_i H accepted
      intro _
      have graph : paused.G = s.G := visible.2.1
      rw [graph] at accepted
      exact ⟨rfl,accepted⟩

private theorem schedulerPublish_nonunit_terminal (P pre post : OnlineProgram) (resume n m T slots : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G prior : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (id u v : ℕ) (w : ℝ) (msg : s.message = ([0,id,u,v],[w])) (nonunit : w ≠ 1)
    (delivered : deliver n m 0 false prior s.message = some s.G) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let ticks := if w ≤ 1 then 8 else 7
    let t := (routed^[ticks] (s,tapes)).1
    t.machine.halted = true ∧ ¬ UnweightedInput t.G ∧ t.outputs = s.outputs := by
  let front := pre++[OnlineInstruction.yield]
  let root := [OnlineInstruction.core (.natConst 1 1)]
  let mount := (schedulerMountCode (pre.length+10) regs).map OnlineInstruction.core
  let tail := root++mount++decomposerUpdateSetup (pre.length+10+mount.length) ++ resetStoreLogCode.map .core ++
    [.core (.jump resume)] ++ post
  have length : front.length = pre.length+1 := by simp [front]
  have shape : P = front ++ unweightedUpdateGuard front.length (pre.length+9) ++ tail := by
    rw [layout,length]
    simp [schedulerPublishCode,front,root,mount,tail,unweightedUpdateGuard,List.append_assoc,Nat.add_assoc]
  have stop := publicUpdateImported_unweightedUpdateGuard_stops front tail (pre.length+9) n m T ε G S ω s
    (pc.trans length.symm) live running id u v w msg nonunit
  dsimp only at stop
  rw [← shape] at stop
  obtain ⟨halted,outputs,graph,transcript⟩ := stop
  have weighted : ¬ UnweightedInput s.G := by
    rcases weightedDeliver_cases delivered with ⟨edge,encoding,out⟩ | ⟨_,encoding,_,_⟩
    · have weight : edge.weight = w := by
        rw [msg] at encoding
        simpa using congrArg Prod.snd encoding.symm
      intro unit
      exact nonunit (weight.symm.trans (unit edge (by simp [out])))
    · rw [msg] at encoding
      have tags := congrArg Prod.fst encoding
      exact (by simp at tags : False).elim
  have routed := publicUpdateImported_schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω (if w ≤ 1 then 8 else 7) transcript
  dsimp only at routed ⊢
  rw [routed]
  exact ⟨halted,graph.symm ▸ weighted,outputs⟩

/-- Check the message already delivered by the public yield and select
the parked decomposer. -/
private theorem schedulerPublish_selectRoot (P pre post : OnlineProgram) (resume n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1) :
    let guardTicks := if add then 7 else 3
    let t := (onlineStep P n m 0 T ε G false S ω)^[guardTicks+1] s
    t = {s with machine := t.machine,work := s.work+(guardTicks+1)} ∧
    t.machine.pc = pre.length+10 ∧ t.machine.halted = false ∧
    t.machine.nr 1 = 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 56 = s.machine.nr 56 ∧ t.machine.nr 57 = s.machine.nr 57 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 1 → j ≠ 8 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 13 → j ≠ 14 → t.machine.rr j = s.machine.rr j) := by
  let run := onlineStep P n m 0 T ε G false S ω
  let guardPre := pre ++ [.yield]
  let guard := unweightedUpdateGuard guardPre.length (pre.length+9)
  let rootPre := guardPre ++ guard
  let root : OnlineProgram := [.core (.natConst 1 1)]
  let rootPost := (schedulerMountCode (pre.length+10) regs).map OnlineInstruction.core ++
    decomposerUpdateSetup (pre.length+10+(schedulerMountCode (pre.length+10) regs).length) ++
    resetStoreLogCode.map .core ++ [.core (.jump resume)] ++ post
  have rootLength : rootPre.length = pre.length+9 := by simp [rootPre,guardPre,guard,unweightedUpdateGuard]
  have guardLength : guardPre.length = pre.length+1 := by simp [guardPre]
  have shape : P = rootPre ++ root ++ rootPost := by
    rw [layout]
    simp [schedulerPublishCode,rootPre,guardPre,guard,root,rootPost,unweightedUpdateGuard,
      List.append_assoc,Nat.add_assoc]
  have guardLayout : P = guardPre ++ unweightedUpdateGuard guardPre.length (pre.length+9) ++ (root ++ rootPost) := by
    simpa [rootPre,guard,List.append_assoc] using shape
  let ticks := if add then 7 else 3
  let checked := run^[ticks] s
  have acceptedMsg : s.message = (if add then ([0,id,u,v],[1]) else ([1,id],[])) := by
    rw [message]
    cases add <;> rfl
  obtain ⟨checkedStatus,checkedPC,checkedLive,checkedN,checkedR,checkedRegs,checkedReals⟩ :=
    publicUpdateImported_unweightedUpdateGuard_accepts P guardPre (root++rootPost) (pre.length+9) n m T ε G S ω s
      guardLayout (pc.trans guardLength.symm) live running add id u v acceptedMsg
  change checked = _ at checkedStatus
  change checked.machine.pc = _ at checkedPC
  change checked.machine.halted = false at checkedLive
  have rootFetch : P[checked.machine.pc]? = some (.core (.natConst 1 1)) := by
    rw [checkedPC,← rootLength,shape,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have checkedRunning : checked.done = false := (congrArg InteractionState.done checkedStatus).trans running
  have fetched : P[pre.length+9]? = some (.core (.natConst 1 1)) := checkedPC ▸ rootFetch
  have select : run checked =
      {checked with
        machine := {checked.machine with
          pc := pre.length+10
          nr := Function.update checked.machine.nr 1 1}
        work := checked.work+1} := by
    simp [run,onlineStep,arithmeticStep,List.getElem?_map,fetched,checkedPC,checkedLive,checkedRunning,Nat.add_assoc]
  have continued : run checked = {checked with machine := (run checked).machine,work := checked.work+1} := by rw [select]
  have charged := administrative_work checkedStatus continued
  rw [Nat.add_comm 1 ticks,select] at charged
  dsimp only
  change let t := run^[ticks+1] s; _
  dsimp only
  rw [Function.iterate_succ_apply',show run^[ticks] s = checked from rfl]
  rw [show onlineStep P n m 0 T ε G false S ω checked = _ from select]
  refine ⟨?_,rfl,checkedLive,by simp,?_,?_,?_,checkedN,checkedR,?_,checkedReals⟩
  · exact charged
  · change Function.update checked.machine.nr 1 1 2 = _
    rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 1)]
    exact checkedRegs 2 (by decide) (by decide)
  · change Function.update checked.machine.nr 1 1 56 = _
    rw [Function.update_of_ne (by decide : (56 : ℕ) ≠ 1)]
    exact checkedRegs 56 (by decide) (by decide)
  · change Function.update checked.machine.nr 1 1 57 = _
    rw [Function.update_of_ne (by decide : (57 : ℕ) ≠ 1)]
    exact checkedRegs 57 (by decide) (by decide)
  · intro j one zero tag
    simp only [Function.update_of_ne one]
    exact checkedRegs j zero tag

private theorem decomposerUpdateSetup_correct (pre post : OnlineProgram) (n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    {old : EncodedUpdate} (input : ChildInputArrays s.machine n m φ G old)
    (separateN : s.machine.nr 17+s.machine.nr 21 ≤ s.machine.nr 19)
    (separateR : s.machine.nr 18+s.machine.nr 22 ≤ s.machine.nr 20)
    (roomN : s.machine.nr 19+4 ≤ s.machine.nr 56)
    (roomR : s.machine.nr 20+1 ≤ s.machine.nr 56)
    (add : Bool) (id u v : ℕ) (w : ℝ) (msg : s.message = forwardedMessage add id u v w) :
    let P := pre ++ decomposerUpdateSetup pre.length ++ post
    let ticks := if add then 41 else 24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+21 ∧ t.machine.halted = false ∧
      ChildInputArrays t.machine n m φ G s.message ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 23 → j ≠ 24 →
        t.machine.nr j = s.machine.nr j) ∧
      (∀ i, i < s.machine.nr 19 ∨ s.machine.nr 19+4 ≤ i → t.machine.nm i = s.machine.nm i) ∧
      (∀ i, i ≠ s.machine.nr 20 → t.machine.rm i = s.machine.rm i) ∧
      (∀ j ≠ 13, t.machine.rr j = s.machine.rr j) := by
  let base := pre.length
  let setup := (decomposerUpdateSetup base).take 14
  let code := pre ++ decomposerUpdateSetup base ++ post
  let f := onlineStep code n m 0 T ε G false S ω
  let count := if add then 4 else 2
  let begin := if add then 12 else 9
  let delivered : InteractionState := {s with
    work := s.work+begin
    machine := {s.machine with
      pc := base+14
      nr := Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update s.machine.nr 8 0) 9 1) 13 (if add then 0 else 1))
        12 (s.machine.nr 19)) 10 0) 23 count) 24 (if add then 1 else 0)
      rr := if add then Function.update s.machine.rr 13 w else s.machine.rr
      rm := if add then Function.update s.machine.rm (s.machine.nr 20) w else s.machine.rm}}
  have staged : f^[begin] s =
      {delivered with machine := {delivered.machine with nr := Function.update delivered.machine.nr 11 count}} := by
    have get (i : Fin 14) : code[base+i.val]? = setup[i.val]? := by
      have h : i.val < (decomposerUpdateSetup base).length := by
        have small := i.isLt
        simp [decomposerUpdateSetup,copyDecomposerNatCode]; omega
      have extracted : (decomposerUpdateSetup base)[i.val]? = setup[i.val]? := by
        symm
        exact List.getElem?_take_of_lt i.isLt
      rw [show code = pre ++ (decomposerUpdateSetup base ++ post) by simp [code,List.append_assoc],
        List.getElem?_append_right (by simp [base]),show base+i.val-pre.length = i.val by simp [base],
        List.getElem?_append_left h,extracted]
    have g0 : code[base]? = some (.core (.natConst 8 0)) := get 0
    have g1 : code[base+1]? = some (.core (.natConst 9 1)) := get 1
    have g2 : code[base+2]? = some (.updateNat 13 8) := get 2
    have g3 : code[base+3]? = some (.core (.natAdd 12 19 8)) := get 3
    have g4 : code[base+4]? = some (.core (.natConst 10 0)) := get 4
    have g5 : code[base+5]? = some (.core (.natBranch 13 8 (base+6) (base+11))) := get 5
    have g6 : code[base+6]? = some (.core (.natConst 23 4)) := get 6
    have g7 : code[base+7]? = some (.core (.natConst 24 1)) := get 7
    have g8 : code[base+8]? = some (.updateReal 13 8) := get 8
    have g9 : code[base+9]? = some (.core (.realStore 20 13)) := get 9
    have g10 : code[base+10]? = some (.core (.jump (base+13))) := get 10
    have g11 : code[base+11]? = some (.core (.natConst 23 2)) := get 11
    have g12 : code[base+12]? = some (.core (.natConst 24 0)) := get 12
    have g13 : code[base+13]? = some (.core (.natAdd 11 23 8)) := get 13
    cases add <;> simp [f,begin,delivered,count,onlineStep,arithmeticStep,List.getElem?_map,hd,hl,
      show s.machine.pc = base from hp,setup,decomposerUpdateSetup,Function.iterate_succ_apply',
      g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,msg,forwardedMessage,Nat.add_assoc]
  let ready := {delivered with machine := {delivered.machine with nr := Function.update delivered.machine.nr 11 count}}
  let prefix' := pre ++ setup
  have length : prefix'.length = base+14 := by
    simp [prefix',setup,decomposerUpdateSetup,copyDecomposerNatCode,base]
  have assembly : code = prefix' ++ copyDecomposerNatCode prefix'.length true ++ post := by
    simp [code,prefix',setup,length,decomposerUpdateSetup,copyDecomposerNatCode,List.append_assoc,base]
  have copy := publicUpdateImported_copyDecomposerNat_correct prefix' post true n m 0 T ε G false S ω ready count
    (by simp [ready,delivered,length]) hl hd (by simp [ready]) (by simp [ready,delivered])
    (by simp [ready,delivered])
  dsimp only at copy
  rw [← assembly] at copy
  let t := f^[7*count+1] ready
  obtain ⟨other,pc,live,real,reals,regs,nat⟩ := copy
  change t.machine.pc = _ at pc
  change t.machine.halted = false at live
  change t.machine.rm = ready.machine.rm at real
  have keep (j : ℕ) (safe : 17 ≤ j ∧ j ≤ 22 ∨ j = 56) : t.machine.nr j = s.machine.nr j := by
    have h := regs j (by omega) (by omega) (by omega) (by omega)
    change t.machine.nr j = ready.machine.nr j at h
    rw [h]
    simp (disch := omega) only [ready,delivered,Function.update_of_ne]
  have naturalLength : s.message.1.length = count := by cases add <;> simp [msg,forwardedMessage,count]
  have realLength : s.message.2.length = (if add then 1 else 0) := by
    cases add <;> simp [msg,forwardedMessage]
  have nLen : t.machine.nr 23 = count := (regs 23 (by decide) (by decide) (by decide) (by decide)).trans
    (by simp [ready,delivered])
  have rLen : t.machine.nr 24 = s.message.2.length := (regs 24 (by decide) (by decide) (by decide) (by decide)).trans
    (by simpa [ready,delivered] using realLength.symm)
  have memory (i : ℕ) : t.machine.nm i =
      if s.machine.nr 19 ≤ i ∧ i < s.machine.nr 19+count then
        s.message.1[i-s.machine.nr 19]?.getD 0 else s.machine.nm i := by
    have h := nat i
    change t.machine.nm i = _ at h
    simpa [ready,delivered] using h
  have arrays : ChildInputArrays t.machine n m φ G s.message := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [keep 17 (by omega),keep 21 (by omega)]
      refine ⟨input.initN.length_eq,fun j hj => ?_⟩
      rw [memory,if_neg (by have len := input.initN.length_eq; omega),input.initN.cells j hj]
    · rw [keep 18 (by omega),keep 22 (by omega)]
      refine ⟨input.initR.length_eq,fun j hj => ?_⟩
      rw [real]
      have before : s.machine.nr 18+j ≠ s.machine.nr 20 := by
        have len := input.initR.length_eq
        omega
      cases add <;> simpa [ready,delivered,Function.update_of_ne before] using input.initR.cells j hj
    · rw [keep 19 (by omega)]
      refine ⟨nLen.trans naturalLength.symm,fun i hi => ?_⟩
      rw [memory,if_pos (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi]
      rfl
    · rw [keep 20 (by omega)]
      refine ⟨rLen,fun i hi => ?_⟩
      rw [real]
      cases add <;> simp [msg,forwardedMessage] at hi ⊢
      have zero : i = 0 := by omega
      subst i
      simp [ready,delivered,msg,forwardedMessage]
    · intro j low high
      interval_cases j
      · change t.machine.nr 17+t.machine.nr 21 ≤ t.machine.nr 56
        rw [keep 17 (by omega),keep 21 (by omega),keep 56 (by omega)]
        exact input.reserved 17 (by decide) (by decide)
      · change t.machine.nr 18+t.machine.nr 22 ≤ t.machine.nr 56
        rw [keep 18 (by omega),keep 22 (by omega),keep 56 (by omega)]
        exact input.reserved 18 (by decide) (by decide)
      · change t.machine.nr 19+t.machine.nr 23 ≤ t.machine.nr 56
        rw [keep 19 (by omega),keep 56 (by omega),nLen]
        have short : count ≤ 4 := by cases add <;> decide
        exact (Nat.add_le_add_left short _).trans roomN
      · change t.machine.nr 20+t.machine.nr 24 ≤ t.machine.nr 56
        rw [keep 20 (by omega),keep 56 (by omega),rLen,realLength]
        exact (Nat.add_le_add_left (show (if add then 1 else 0) ≤ 1 by cases add <;> decide) _).trans roomR
  have time : (if add then 41 else 24) = (7*count+1)+begin := by cases add <;> decide
  change let t := f^[if add then 41 else 24] s; _
  dsimp only
  rw [time,Function.iterate_add_apply f (7*count+1) begin,staged]
  refine ⟨?_,pc.trans (by simp [length,base,Nat.add_assoc]),live,arrays,?_,?_,?_,?_⟩
  · change t = {s with machine := t.machine,work := s.work+((7*count+1)+begin)}
    change t = {ready with machine := t.machine,work := ready.work+7*count+1} at other
    rw [other]
    simp [ready,delivered,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · intro j h8 h9 h10 h11 h12 h13 h23 h24
    change t.machine.nr j = s.machine.nr j
    rw [show t.machine.nr j = ready.machine.nr j from regs j h10 h11 h12 h13]
    dsimp only [ready,delivered]
    rw [Function.update_of_ne h11,Function.update_of_ne h24,Function.update_of_ne h23,
      Function.update_of_ne h10,Function.update_of_ne h12,Function.update_of_ne h13,
      Function.update_of_ne h9,Function.update_of_ne h8]
  · intro i outside
    rw [memory,if_neg]
    have bound : count ≤ 4 := by cases add <;> decide
    omega
  · intro i different
    rw [real]
    cases add <;> simp [ready,delivered,Function.update_of_ne different]
  · intro j different
    change t.machine.rr j = _
    rw [show t.machine.rr = ready.machine.rr from reals]
    cases add <;> simp [ready,delivered,Function.update_of_ne different]

private theorem schedulerPublic_branch (P pre post : OnlineProgram) (resume slots n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G prior : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false)
    (priorValid : ValidGraph n prior) (capacity : prior.length ≤ m) (unit : UnweightedInput prior)
    (deliverIfLive : s.done = false → deliver n m 0 false prior s.message = some s.G) :
    (∃ ticks, let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)).1
      (t.done = true ∨ t.machine.halted = true ∧ ¬UnweightedInput t.G) ∧ t.outputs = s.outputs) ∨
    (s.done = false ∧ ValidGraph n s.G ∧ s.G.length ≤ m ∧ UnweightedInput s.G ∧
      ∃ add id u v, s.message = forwardedMessage add id u v 1) := by
  cases done : s.done with
  | true => exact Or.inl ⟨0,Or.inl done,rfl⟩
  | false =>
    have delivered := deliverIfLive done
    have valid := weightedDeliver_valid priorValid capacity delivered
    rcases weightedDeliver_cases delivered with ⟨e,encoding,graph⟩ | ⟨id,encoding,_,graph⟩
    · by_cases weight : e.weight = 1
      · refine Or.inr ⟨rfl,valid.1,valid.2,?_,true,e.id,e.u,e.v,?_⟩
        · intro x hx
          rw [graph] at hx
          rcases List.mem_append.mp hx with h | h
          · exact unit x h
          · simpa only [List.mem_singleton.mp h] using weight
        · simp [encoding,forwardedMessage,weight]
      · have stop := schedulerPublish_nonunit_terminal P pre post resume n m T slots regs ε G prior S ω s tapes
          layout pc live done e.id e.u e.v e.weight encoding weight delivered
        exact Or.inl ⟨if e.weight ≤ 1 then 8 else 7,Or.inr ⟨stop.1,stop.2.1⟩,stop.2.2⟩
    · refine Or.inr ⟨rfl,valid.1,valid.2,?_,false,id,0,0,encoding⟩
      intro e h
      rw [graph] at h
      exact unit e (List.mem_filter.mp h).1

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (base resume : ℕ) (regs : List (Bool × ℕ)),
    (schedulerPublishCode base resume regs)[0]? = some .yield) ∧
  (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (resume n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false),
    let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
    let t := onlineStep P n m 0 T ε G false S ω s
    t.outputs = s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] ∧
    t.work = s.work+1 ∧ t.history.2.2 = s.history.2.2) ∧
  (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (resume n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false),
    let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
    let t := onlineStep P n m 0 T ε G false S ω s
    let reply := S (pausedYield P n m 0 T ε G false ω s).history
    t.machine = {s.machine with pc := pre.length+1} ∧
      (t.done = false → t.message = reply ∧ deliver n m 0 false s.G reply = some t.G)) ∧
  (∀ (P pre post : OnlineProgram) (resume n m T slots : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G prior : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (id u v : ℕ) (w : ℝ) (msg : s.message = ([0,id,u,v],[w])) (nonunit : w ≠ 1)
    (delivered : deliver n m 0 false prior s.message = some s.G),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let ticks := if w ≤ 1 then 8 else 7
    let t := (routed^[ticks] (s,tapes)).1
    t.machine.halted = true ∧ ¬ UnweightedInput t.G ∧ t.outputs = s.outputs) ∧
  (∀ (P pre post : OnlineProgram) (resume n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1),
    let guardTicks := if add then 7 else 3
    let t := (onlineStep P n m 0 T ε G false S ω)^[guardTicks+1] s
    t = {s with machine := t.machine,work := s.work+(guardTicks+1)} ∧
    t.machine.pc = pre.length+10 ∧ t.machine.halted = false ∧
    t.machine.nr 1 = 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 56 = s.machine.nr 56 ∧ t.machine.nr 57 = s.machine.nr 57 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 1 → j ≠ 8 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 13 → j ≠ 14 → t.machine.rr j = s.machine.rr j)) ∧
  (∀ (pre post : OnlineProgram) (n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    {old : EncodedUpdate} (input : ChildInputArrays s.machine n m φ G old)
    (separateN : s.machine.nr 17+s.machine.nr 21 ≤ s.machine.nr 19)
    (separateR : s.machine.nr 18+s.machine.nr 22 ≤ s.machine.nr 20)
    (roomN : s.machine.nr 19+4 ≤ s.machine.nr 56)
    (roomR : s.machine.nr 20+1 ≤ s.machine.nr 56)
    (add : Bool) (id u v : ℕ) (w : ℝ) (msg : s.message = forwardedMessage add id u v w),
    let P := pre ++ decomposerUpdateSetup pre.length ++ post
    let ticks := if add then 41 else 24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+21 ∧ t.machine.halted = false ∧
      ChildInputArrays t.machine n m φ G s.message ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 23 → j ≠ 24 →
        t.machine.nr j = s.machine.nr j) ∧
      (∀ i, i < s.machine.nr 19 ∨ s.machine.nr 19+4 ≤ i → t.machine.nm i = s.machine.nm i) ∧
      (∀ i, i ≠ s.machine.nr 20 → t.machine.rm i = s.machine.rm i) ∧
      (∀ j ≠ 13, t.machine.rr j = s.machine.rr j)) ∧
  (∀ (P pre post : OnlineProgram) (resume slots n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G prior : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false)
    (priorValid : ValidGraph n prior) (capacity : prior.length ≤ m) (unit : UnweightedInput prior)
    (deliverIfLive : s.done = false → deliver n m 0 false prior s.message = some s.G),
    (∃ ticks, let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)).1
      (t.done = true ∨ t.machine.halted = true ∧ ¬UnweightedInput t.G) ∧ t.outputs = s.outputs) ∨
    (s.done = false ∧ ValidGraph n s.G ∧ s.G.length ≤ m ∧ UnweightedInput s.G ∧
      ∃ add id u v, s.message = forwardedMessage add id u v 1)) :=
  ⟨@schedulerPublishCode_entry,
    @schedulerPublishCode_snapshot,
    @schedulerPublishCode_postState,
    @schedulerPublish_nonunit_terminal,
    @schedulerPublish_selectRoot,
    @decomposerUpdateSetup_correct,
    @schedulerPublic_branch⟩

#print axioms solution
