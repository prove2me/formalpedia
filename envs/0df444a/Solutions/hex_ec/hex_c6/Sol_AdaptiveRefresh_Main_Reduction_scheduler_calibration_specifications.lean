-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_calibration_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T13:54:44.382503+00:00
-- url     : https://prove2.me/submissions/b6533baa-d69c-43db-af3b-e0e3515cc5cf

import Definitions.hex_b6.hex_af.Def_AdaptiveRefresh_Main_Reduction_SchedulerCalibration
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1350000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler

private theorem calibration_importedCoreFetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem calibration_importedGuardedTransfer : (∀ (pre code post : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : (ℕ → ℝ)) (s : InteractionState) (ticks : ℕ),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let installed := onlineStep (pre++code++post) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      ∀ i < ticks, let q := installed^[i] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1

private theorem onlineStep_control_register
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (r : ℕ)
    («protected» : ∀ op, P[s.machine.pc]? = some op → destination op ≠ some (false,r)) :
    (onlineStep P n m b T ε G dec S ω s).machine.nr r = s.machine.nr r := by
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,stopped]
  have running : s.done = false := by cases h : s.done <;> simp_all
  have live : s.machine.halted = false := by cases h : s.machine.halted <;> simp_all
  cases fetch : P[s.machine.pc]? with
  | none => simp [onlineStep,stopped,fetch]
  | some op =>
    have unused := «protected» op fetch
    cases op with
    | core arith =>
      rw [calibration_importedCoreFetch P n m b T ε G dec S ω s arith running live fetch]
      have core : (onlineCoreCode P)[s.machine.pc]? = some arith := by simp [onlineCoreCode,fetch]
      cases arith <;> simp_all [arithmeticStep,destination,writtenRegister,Function.update_apply] <;>
        first | (intro equal; exact («protected» equal.symm).elim) | (split <;> rfl)
    | yield =>
      simp only [onlineStep,stopped,if_false,fetch]
      repeat' first | rfl | split
    | _ => simp_all [onlineStep,destination,Function.update_apply] <;>
        (intro equal; exact («protected» equal.symm).elim)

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

private theorem SchedulerCalibrationFrame.refl (s : ArithmeticState) : SchedulerCalibrationFrame s s :=
  ⟨rfl,rfl,rfl⟩

private theorem SchedulerCalibrationFrame.trans {s t u : ArithmeticState}
    (prior : SchedulerCalibrationFrame s t) (next : SchedulerCalibrationFrame t u) :
    SchedulerCalibrationFrame s u :=
  ⟨next.logBase.trans prior.logBase,next.rootStride.trans prior.rootStride,
    next.samplerStrength.trans prior.samplerStrength⟩

private theorem BernsteinReplayCalibrated.advance {bits floor strength : ℕ} {s t : ArithmeticState}
    (ready : BernsteinReplayCalibrated bits floor strength s) (frame : SchedulerCalibrationFrame s t) :
    BernsteinReplayCalibrated bits floor strength t :=
  ⟨frame.logBase.trans ready.1,frame.rootStride.trans ready.2.1,frame.samplerStrength.trans ready.2.2⟩

private theorem schedulerCore_calibration
    {P : OnlineProgram} {n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {op : ArithmeticInstruction}
    (fetch : P[s.machine.pc]? = some (.core op))
    (safe : SchedulerCalibrationInstruction op) :
    SchedulerCalibrationFrame s.machine (onlineStep P n m 0 T ε G false S ω s).machine := by
  have frame (j : ℕ) (protectedRegister : destination (.core op) ≠ some (false,j)) :
      (onlineStep P n m 0 T ε G false S ω s).machine.nr j = s.machine.nr j := by
    apply onlineStep_control_register P n m 0 T ε G false S ω s j
    intro actual read
    have same : actual = .core op := Option.some.inj (read.symm.trans fetch)
    simpa only [same] using protectedRegister
  refine ⟨frame 38 safe.1,frame 61 safe.2.1,?_⟩
  have realSafe := safe.2.2
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,inactive]
  · cases op <;>
      simp_all [destination,writtenRegister,onlineStep,arithmeticStep,Function.update_apply] <;>
      (intro eq; symm at eq; contradiction)

private theorem schedulerRun_calibration
    {P : OnlineProgram} {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (scope : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      ∃ op : ArithmeticInstruction, P[q.machine.pc]? = some (.core op) ∧ SchedulerCalibrationInstruction op) :
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine := by
  have frames (i : ℕ) (before : i ≤ ticks) :
      SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine := by
    induction i with
    | zero => exact SchedulerCalibrationFrame.refl s.machine
    | succ i ih =>
      obtain ⟨op,fetch,safe⟩ := scope i (by omega)
      rw [Function.iterate_succ_apply']
      exact (ih (by omega)).trans (schedulerCore_calibration fetch safe)
  exact frames ticks le_rfl

private theorem schedulerBlock_calibration_instruction
    {P pre post : OnlineProgram} {block : List ArithmeticInstruction}
    (layout : P = pre++block.map .core++post)
    (safe : ∀ op ∈ block, SchedulerCalibrationInstruction op)
    {pc : ℕ} (lower : pre.length ≤ pc) (upper : pc < pre.length+block.length) :
    ∃ op : ArithmeticInstruction, P[pc]? = some (.core op) ∧ SchedulerCalibrationInstruction op := by
  apply schedulerBlock_instruction layout
  · intro inst member
    obtain ⟨op,found,rfl⟩ := List.mem_map.mp member
    exact ⟨op,rfl,safe op found⟩
  · exact lower
  · simpa only [List.length_map] using upper

private theorem schedulerPlacedBlock_calibration
    {P pre post : OnlineProgram} {block : List ArithmeticInstruction}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre++block.map .core++post)
    (checked : ∀ op ∈ block, SchedulerCalibrationInstruction op)
    (window : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+block.length) :
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine := by
  apply schedulerRun_calibration
  intro i before
  exact schedulerBlock_calibration_instruction layout checked (window i before).1 (window i before).2

private theorem schedulerCalibration_relocate (atPC : ℕ) (op : ArithmeticInstruction)
    (safe : SchedulerCalibrationInstruction op) : SchedulerCalibrationInstruction (relocateBranch atPC op) := by
  cases op <;> simpa [SchedulerCalibrationInstruction,destination,writtenRegister,relocateBranch] using safe

private def checksCalibration (op : ArithmeticInstruction) : Bool :=
  let dst := destination (.core op)
  decide (dst ≠ some (false,38)) &&
    decide (dst ≠ some (false,61)) && decide (dst ≠ some (true,62))

private theorem checksCalibration_sound (op : ArithmeticInstruction)
    (ok : checksCalibration op = true) : SchedulerCalibrationInstruction op := by
  simpa [checksCalibration,SchedulerCalibrationInstruction,and_assoc] using ok

private def checksCoreCalibration : OnlineInstruction → Bool
  | .core op => checksCalibration op
  | _ => false

private theorem checksCoreCalibration_sound (inst : OnlineInstruction)
    (ok : checksCoreCalibration inst = true) : ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op := by
  cases inst with
  | core op => exact ⟨op,rfl,checksCalibration_sound op ok⟩
  | _ => simp [checksCoreCalibration] at ok

private theorem schedulerPrepass_calibration_instruction (base retire replay : ℕ) :
    ∀ op ∈ schedulerFramePrepassCode base retire replay, SchedulerCalibrationInstruction op := by
  have all : (schedulerFramePrepassCode base retire replay).all checksCalibration = true := rfl
  exact fun op member => checksCalibration_sound op (List.all_eq_true.mp all op member)

private theorem schedulerReplay_calibration_instruction (base finish erase birth : ℕ) :
    ∀ op ∈ schedulerFrameReplayCode base finish erase birth, SchedulerCalibrationInstruction op := by
  have all : (schedulerFrameReplayCode base finish erase birth).all checksCalibration = true := rfl
  exact fun op member => checksCalibration_sound op (List.all_eq_true.mp all op member)

private theorem schedulerRetire_calibration_instruction (base dispatch : ℕ) :
    ∀ inst ∈ schedulerRetireCode base dispatch, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op := by
  have all : (schedulerRetireCode base dispatch).all checksCoreCalibration = true := rfl
  exact fun inst member => checksCoreCalibration_sound inst (List.all_eq_true.mp all inst member)

private theorem schedulerGuarded_calibration
    {P pre block post : OnlineProgram}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre ++ block ++ post)
    (checked : ∀ inst ∈ block, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op)
    (running : ((onlineStep (bernsteinGuardedBlock pre.length block) n m 0 T ε G false S ω)^[ticks] s).done = false)
    (live : ((onlineStep (bernsteinGuardedBlock pre.length block) n m 0 T ε G false S ω)^[ticks] s).machine.halted = false) :
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine := by
  obtain ⟨_, window⟩ := calibration_importedGuardedTransfer pre block post n m T ε G S ω s ticks running live
  subst P
  apply schedulerRun_calibration
  intro i before
  exact schedulerBlock_instruction rfl checked (window i before).1 (window i before).2

private theorem schedulerPadded_calibration
    {P pre post : OnlineProgram} {code : ℕ → OnlineProgram}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre ++ code pre.length ++ post)
    (checked : ∀ inst ∈ code pre.length, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op)
    (running : s.done = false)
    (localRun : ∀ padding : OnlineProgram, padding.length = pre.length →
      let q := (onlineStep (padding ++ code padding.length) n m 0 T ε G false S ω)^[ticks] s
      q = {s with machine := q.machine, work := s.work+ticks} ∧ q.machine.halted = false) :
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine := by
  let padding := List.replicate pre.length (OnlineInstruction.core .halt)
  have length : padding.length = pre.length := List.length_replicate
  obtain ⟨state,live⟩ := localRun padding length
  rw [length] at state live
  exact schedulerGuarded_calibration layout checked ((congrArg InteractionState.done state).trans running) live

private theorem schedulerPrepass_padded_calibration
    {P pre post : OnlineProgram} {retire replay n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post)
    (running : s.done = false)
    (localRun : ∀ padding : OnlineProgram, padding.length = pre.length →
      let q := (onlineStep (padding ++ (schedulerFramePrepassCode padding.length retire replay).map .core)
        n m 0 T ε G false S ω)^[ticks] s
      q = {s with machine := q.machine, work := s.work+ticks} ∧ q.machine.halted = false) :
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine := by
  apply schedulerPadded_calibration (code := fun start => (schedulerFramePrepassCode start retire replay).map .core)
    layout _ running localRun
  intro inst member
  obtain ⟨op, found, rfl⟩ := List.mem_map.mp member
  exact ⟨op, rfl, schedulerPrepass_calibration_instruction _ _ _ op found⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler

theorem solution :
  (∀ (s : ArithmeticState),
    SchedulerCalibrationFrame s s) ∧
  (∀ {s t u : ArithmeticState}
    (prior : SchedulerCalibrationFrame s t) (next : SchedulerCalibrationFrame t u),
    SchedulerCalibrationFrame s u) ∧
  (∀ {bits floor strength : ℕ} {s t : ArithmeticState}
    (ready : BernsteinReplayCalibrated bits floor strength s) (frame : SchedulerCalibrationFrame s t),
    BernsteinReplayCalibrated bits floor strength t) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {op : ArithmeticInstruction}
    (fetch : P[s.machine.pc]? = some (.core op))
    (safe : SchedulerCalibrationInstruction op),
    SchedulerCalibrationFrame s.machine (onlineStep P n m 0 T ε G false S ω s).machine) ∧
  (∀ {P : OnlineProgram} {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (scope : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      ∃ op : ArithmeticInstruction, P[q.machine.pc]? = some (.core op) ∧ SchedulerCalibrationInstruction op),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) ∧
  (∀ {P pre post : OnlineProgram} {block : List ArithmeticInstruction}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre++block.map .core++post)
    (checked : ∀ op ∈ block, SchedulerCalibrationInstruction op)
    (window : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+block.length),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) ∧
  (∀ (atPC : ℕ) (op : ArithmeticInstruction)
    (safe : SchedulerCalibrationInstruction op),
    SchedulerCalibrationInstruction (relocateBranch atPC op)) ∧
  (∀ (base retire replay : ℕ),
    ∀ op ∈ schedulerFramePrepassCode base retire replay, SchedulerCalibrationInstruction op) ∧
  (∀ (base finish erase birth : ℕ),
    ∀ op ∈ schedulerFrameReplayCode base finish erase birth, SchedulerCalibrationInstruction op) ∧
  (∀ (base dispatch : ℕ),
    ∀ inst ∈ schedulerRetireCode base dispatch, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op) ∧
  (∀ {P pre block post : OnlineProgram}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre ++ block ++ post)
    (checked : ∀ inst ∈ block, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op)
    (running : ((onlineStep (bernsteinGuardedBlock pre.length block) n m 0 T ε G false S ω)^[ticks] s).done = false)
    (live : ((onlineStep (bernsteinGuardedBlock pre.length block) n m 0 T ε G false S ω)^[ticks] s).machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) ∧
  (∀ {P pre post : OnlineProgram} {code : ℕ → OnlineProgram}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre ++ code pre.length ++ post)
    (checked : ∀ inst ∈ code pre.length, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op)
    (running : s.done = false)
    (localRun : ∀ padding : OnlineProgram, padding.length = pre.length →
      let q := (onlineStep (padding ++ code padding.length) n m 0 T ε G false S ω)^[ticks] s
      q = {s with machine := q.machine, work := s.work+ticks} ∧ q.machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) ∧
  (∀ {P pre post : OnlineProgram} {retire replay n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post)
    (running : s.done = false)
    (localRun : ∀ padding : OnlineProgram, padding.length = pre.length →
      let q := (onlineStep (padding ++ (schedulerFramePrepassCode padding.length retire replay).map .core)
        n m 0 T ε G false S ω)^[ticks] s
      q = {s with machine := q.machine, work := s.work+ticks} ∧ q.machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) :=
  ⟨@SchedulerCalibrationFrame.refl, @SchedulerCalibrationFrame.trans, @BernsteinReplayCalibrated.advance, @schedulerCore_calibration, @schedulerRun_calibration, @schedulerPlacedBlock_calibration, @schedulerCalibration_relocate, @schedulerPrepass_calibration_instruction, @schedulerReplay_calibration_instruction, @schedulerRetire_calibration_instruction, @schedulerGuarded_calibration, @schedulerPadded_calibration, @schedulerPrepass_padded_calibration⟩

#print axioms solution
