-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expanderLoop_clippedAtCallback
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-13T00:46:35.928654+00:00
-- url     : https://prove2.me/submissions/ac923965-abb3-46db-a6bd-7faa57190511

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
import Theorems.hex_62.hex_c4.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_dispatch_entry
import Theorems.hex_07.hex_d9.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_trace

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def callbackPCNext (pc : ℕ) : OnlineInstruction → List ℕ
  | .core (.natBranch _ _ yes no) => [yes, no]
  | .core (.realBranch _ _ yes no) => [yes, no]
  | .core (.jump target) => [target]
  | .core .halt => [pc]
  | _ => [pc + 1]

private def callbackPCCheck (row : OnlineInstruction × ℕ) : Bool :=
  let pc := row.2
  (callbackPCNext pc row.1).all fun next =>
    decide ((201 ≤ pc → 201 ≤ next) ∧
      (143 ≤ pc ∧ pc < 201 → 143 ≤ next ∧ next < 201))

private theorem callbackPC_checked (K : ℕ) :
    ((sampledRefreshProgram K).zipIdx.all callbackPCCheck) = true := by
  rfl

private theorem callbackPC_fetch (K pc : ℕ) (op : OnlineInstruction)
    (atPC : (sampledRefreshProgram K)[pc]? = some op) {next : ℕ}
    (possible : next ∈ callbackPCNext pc op) :
    (201 ≤ pc → 201 ≤ next) ∧
      (143 ≤ pc ∧ pc < 201 → 143 ≤ next ∧ next < 201) := by
  obtain ⟨inside, h⟩ := List.getElem?_eq_some_iff.mp atPC
  have listed : (op, pc) ∈ (sampledRefreshProgram K).zipIdx := by
    have witness : ∃ row ∈ (sampledRefreshProgram K).zipIdx, row = (op, pc) :=
      List.exists_mem_zipIdx'.mpr ⟨pc, inside, congrArg (fun value => (value, pc)) h⟩
    obtain ⟨row, member, rfl⟩ := witness
    exact member
  have passed : callbackPCCheck (op, pc) = true :=
    List.all_eq_true.mp (callbackPC_checked K) _ listed
  exact of_decide_eq_true (List.all_eq_true.mp passed _ possible)

private theorem callbackPC_step (P : OnlineProgram) {n m T : ℕ} {eta : ℝ}
    {G : Graph} {S : Strategy} {tape : BucketTape} (s : InteractionState)
    {I : ℕ → Prop} (current : I s.machine.pc)
    (closed : ∀ op, P[s.machine.pc]? = some op →
      ∀ next ∈ callbackPCNext s.machine.pc op, I next) :
    I (onlineStep P n m 0 T eta G true S tape s).machine.pc := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simpa [onlineStep, inactive] using current
  have openRun : s.done = false := Bool.eq_false_of_not_eq_true (not_or.mp inactive).1
  have running : s.machine.halted = false := Bool.eq_false_of_not_eq_true (not_or.mp inactive).2
  cases atPC : P[s.machine.pc]? with
  | none => simpa [onlineStep, inactive, atPC] using current
  | some instruction =>
    have possible := closed instruction atPC
    cases instruction with
    | core op =>
      cases op <;>
        simp [onlineStep, openRun, atPC, arithmeticStep, running, List.getElem?_map] <;>
        apply possible
      all_goals first
        | exact List.mem_singleton_self _
        | (simp only [callbackPCNext]; split <;> simp)
    | yield =>
      simp only [onlineStep, inactive, if_false, atPC]
      split
      · exact possible _ (by simp [callbackPCNext])
      · split <;> exact possible _ (by simp [callbackPCNext])
    | inputNat | inputReal | updateNat | updateReal | uniform =>
      simpa [onlineStep, inactive, atPC] using possible _ (by simp [callbackPCNext])

private theorem callbackPC_forward (K n m T : ℕ) (eta : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (I : ℕ → Prop)
    (closed : ∀ pc op next, I pc → (sampledRefreshProgram K)[pc]? = some op →
      next ∈ callbackPCNext pc op → I next)
    {start finish : ℕ} (time : start ≤ finish)
    (initial : I (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape start).machine.pc) :
    I (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape finish).machine.pc := by
  induction finish, time using Nat.le_induction with
  | base => exact initial
  | succ j _ ih =>
      simp only [interaction, Function.iterate_succ_apply']
      exact callbackPC_step _ _ ih (fun op atPC next possible => closed _ op next ih atPC possible)

private theorem expanderClipped_pc_bound (K n m T : ℕ) (eta : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (valid : ValidGraph n G) (cap : G.length ≤ m)
    (unit : UnweightedInput G) (positive : 0 < eta)
    (clip : budgetSamplingRate K m eta (initialMaxDegree n G) = 1) (tick : ℕ) :
    (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape tick).machine.pc < 201 := by
  obtain ⟨start, _, atEntry, _⟩ :=
    RAMImplementation.ram_exact_dispatch_entry K n m T eta G S tape valid cap unit positive (Or.inr clip)
  by_cases late : start ≤ tick
  · exact (callbackPC_forward K n m T eta G S tape (fun pc => 143 ≤ pc ∧ pc < 201)
      (fun pc op next inside atPC possible => (callbackPC_fetch K pc op atPC possible).2 inside)
      late (by rw [atEntry]; decide)).2
  · by_contra bound
    have atStart := callbackPC_forward K n m T eta G S tape (fun pc => 201 ≤ pc)
      (fun pc op next inside atPC possible => (callbackPC_fetch K pc op atPC possible).1 inside)
      (by omega : tick ≤ start) (by omega : 201 ≤
        (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape tick).machine.pc)
    have dispatchPC : (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape start).machine.pc = 143 := atEntry
    change 201 ≤ (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape start).machine.pc at atStart
    omega


theorem onlineStep_yield_outputs (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield) :
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] := by
  simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch]
  split
  · rfl
  · split <;> rfl

theorem onlineStep_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,inactive]
  · simp only [onlineStep,if_neg inactive]
    cases hf : P[s.machine.pc]? with
    | none => simp
    | some op =>
      cases op <;> simp
      split
      · simp
      · split <;> simp

theorem interaction_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    exact ih.trans (onlineStep_outputs_prefix P n m b T ε G dec S ω _)

theorem interaction_after_inactive (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true) :
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω j) = _
    rw [ih]
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω i) =
      interaction P n m b T ε G dec S ω i
    simp [onlineStep,hinactive]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A live yield inherits the timed exact output at its position in an
audited terminating execution. This works for the standalone exact
child and the sampler's clipped branch. -/
theorem expanderExactCheckpoint_of_terminal (P : OnlineProgram) (n m T first : ℕ)
    (eta : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (tick stop : ℕ)
    (finish : (interaction P n m 0 T eta G true S tape stop).done = true)
    (frames : ∀ j o, (interaction P n m 0 T eta G true S tape stop).outputs[j]? = some o →
      o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = first + 27 * j) :
    let s := interaction P n m 0 T eta G true S tape tick
    s.done = false → s.machine.halted = false → P[s.machine.pc]? = some .yield →
      s.G.Sublist G ∧ (readOutput s.machine).Perm s.G ∧
      s.work + 1 = first + 27 * s.outputs.length := by
  let run := interaction P n m 0 T eta G true S tape
  let s := run tick
  dsimp only
  intro hDone hLive hYield
  have earlier : tick < stop := by
    by_contra! late
    have inactive := interaction_after_inactive P n m 0 T eta G true S tape late (Or.inl finish)
    have same := congrArg InteractionState.done inactive
    rw [hDone, finish] at same
    contradiction
  let snapshot : Snapshot := ⟨s.G, readOutput s.machine, s.work + 1⟩
  have output : (run (tick + 1)).outputs = s.outputs ++ [snapshot] := by
    have next : run (tick + 1) = onlineStep P n m 0 T eta G true S tape s := by
      simp only [run, s, interaction, Function.iterate_succ_apply']
    rw [next]
    exact onlineStep_yield_outputs P n m 0 T eta G true S tape s hDone hLive hYield
  have prefixAt := interaction_outputs_prefix P n m 0 T eta G true S tape (Nat.succ_le_of_lt earlier)
  change (run (tick + 1)).outputs <+: (run stop).outputs at prefixAt
  obtain ⟨tail, hTail⟩ := prefixAt
  have found : (run stop).outputs[s.outputs.length]? = some snapshot := by
    rw [← hTail, output, List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  exact frames s.outputs.length snapshot found


private theorem expanderClippedCheckpoint (K n m T : ℕ) (eta : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape)
    (hValid : ValidGraph n G) (hCap : G.length ≤ m) (hUnit : UnweightedInput G)
    (hEta : 0 < eta) (hClipped : budgetSamplingRate K m eta (initialMaxDegree n G) = 1)
    (tick : ℕ) :
    let s := interaction (sampledRefreshProgram K) n m 0 T eta G true S tape tick
    s.done = false → s.machine.halted = false → (sampledRefreshProgram K)[s.machine.pc]? = some .yield →
      s.G.Sublist G ∧ (readOutput s.machine).Perm s.G := by
  obtain ⟨first, _, stop, finish, _, frames⟩ :=
    RAMImplementation.ram_exact_trace K n m T eta G S tape hValid hCap hUnit hEta (Or.inr hClipped)
  dsimp only
  intro hDone hLive hYield
  obtain ⟨sub, perm, _⟩ := expanderExactCheckpoint_of_terminal (sampledRefreshProgram K)
    n m T first eta G S tape tick stop finish frames hDone hLive hYield
  exact ⟨sub, perm⟩

def realOperands : OnlineInstruction → List ℕ
  | .core (.realConst d _) | .core (.realLoad d _) | .core (.realStore _ d) => [d]
  | .core (.realAdd d x y) | .core (.realSub d x y) | .core (.realMul d x y) |
    .core (.realDiv d x y) => [d,x,y]
  | .core (.realBranch x y _ _) => [x,y]
  | .inputReal d _ | .updateReal d _ | .uniform d => [d]
  | _ => []

/-- Changing an unused real register commutes with one ordinary RAM step.
The history depends only on the operands the instruction actually reads. -/
theorem onlineStep_unusedRealParameter (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (r : ℕ) (x : ℝ) (s : InteractionState)
    (unused : ∀ op, P[s.machine.pc]? = some op → r ∉ realOperands op) :
    onlineStep P n m b T η G dec S ω (supplyRealParameter r x s) =
      supplyRealParameter r x (onlineStep P n m b T η G dec S ω s) := by
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [supplyRealParameter,onlineStep,stopped]
  cases fetch : P[s.machine.pc]? with
  | none => simp [supplyRealParameter,onlineStep,stopped,fetch]
  | some op =>
    have clean := unused op fetch
    cases op with
    | core ins =>
      have live : s.machine.halted = false := by
        cases h : s.machine.halted <;> simp_all
      cases ins <;>
        simp [realOperands] at clean <;>
        simp [supplyRealParameter,onlineStep,stopped,live,fetch,arithmeticStep,Function.update_apply,
          ne_comm,clean] <;> try (split <;> simp_all) <;> apply Function.update_comm <;> tauto
    | yield =>
      let H := readOutput s.machine
      let hist : History := (s.history.1 ++ [s.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
        s.history.2.1 ++ H.map Edge.weight,s.history.2.2)
      have out : readOutput (supplyRealParameter r x s).machine = H := rfl
      by_cases last : T ≤ s.outputs.length
      · simp [supplyRealParameter,onlineStep,stopped,fetch,out,readOutput,last]
      · cases update : deliver n m b dec s.G (S hist) <;>
          simp [hist,H,readOutput] at update <;>
          simp [supplyRealParameter,onlineStep,stopped,fetch,readOutput,last,update]
    | _ =>
      simp [realOperands] at clean
      simp [supplyRealParameter,onlineStep,stopped,fetch,ne_comm,clean] <;> apply Function.update_comm <;> tauto

/-- The first use sets the initial sampling rate. The second reconstructs
the maximum degree from the inverse sampling rate. -/
theorem sampledStrength_locations (K : ℕ) :
    (sampledRefreshProgram K)[126]? = some (.core (.realConst 61 ((10000*K : ℕ) : ℚ))) ∧
    (sampledRefreshProgram K)[316]? = some (.core (.realConst 144 ((10000*K : ℕ) : ℚ))) := by
  constructor <;> rfl

theorem sampledStrength_replace (K : ℕ) :
    ((sampledRefreshProgram 0).set 126 (.core (.realConst 61 ((10000*K : ℕ) : ℚ)))).set 316
      (.core (.realConst 144 ((10000*K : ℕ) : ℚ))) = sampledRefreshProgram K := by
  rfl

theorem configurableAdditive_step (K coefficient zero n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (scale : s.machine.rr coefficient = (10000*K : ℕ)) (hzero : s.machine.rr zero = 0) :
    onlineStep (configurableAdditiveProgram coefficient zero) n m b T η G dec S ω s =
      onlineStep (sampledRefreshProgram K) n m b T η G dec S ω s := by
  let A := configurableAdditiveProgram coefficient zero
  let B := sampledRefreshProgram K
  have in126 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).1).1
  have in316 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).2).1
  have pa : A[126]? = some (.core (.realAdd 61 coefficient zero)) := by
    simp [A,configurableAdditiveProgram,List.getElem?_set_self in126]
  have pb : A[316]? = some (.core (.realAdd 144 coefficient zero)) := by
    unfold A configurableAdditiveProgram
    apply List.getElem?_set_self
    simpa using in316
  change onlineStep A n m b T η G dec S ω s = onlineStep B n m b T η G dec S ω s
  by_cases done : s.done = true
  · simp [onlineStep,done]
  by_cases halt : s.machine.halted = true
  · simp [onlineStep,halt]
  by_cases here : s.machine.pc = 126
  · simp [onlineStep,arithmeticStep,done,halt,here,pa,B,(sampledStrength_locations K).1,scale,hzero]
  by_cases there : s.machine.pc = 316
  · simp [onlineStep,arithmeticStep,done,halt,there,pb,B,(sampledStrength_locations K).2,scale,hzero]
  have same : A[s.machine.pc]? = B[s.machine.pc]? := by
    simp [A,configurableAdditiveProgram,B,← sampledStrength_replace K,Ne.symm here,Ne.symm there]
  cases fetch : B[s.machine.pc]? with
  | none => simp [onlineStep,done,halt,fetch,same]
  | some op =>
    cases op <;> simp [onlineStep,done,halt,fetch,same,arithmeticStep]

theorem samplingScratchRegisters :
    ((sampledRefreshProgram 0).all fun op =>
      decide (2000 ∉ realOperands op ∧ 2001 ∉ realOperands op)) = true := by
  decide

theorem sampledScratchUnused (K pc : ℕ) {op : OnlineInstruction}
    (h : (sampledRefreshProgram K)[pc]? = some op) :
    2000 ∉ realOperands op ∧ 2001 ∉ realOperands op := by
  by_cases first : pc = 126
  · subst pc
    rw [(sampledStrength_locations K).1] at h
    cases h
    simp [realOperands]
  by_cases second : pc = 316
  · subst pc
    rw [(sampledStrength_locations K).2] at h
    cases h
    simp [realOperands]
  have found : (sampledRefreshProgram 0)[pc]? = some op := by
    simpa only [← sampledStrength_replace K,List.getElem?_set_ne (Ne.symm first),
      List.getElem?_set_ne (Ne.symm second)] using h
  exact of_decide_eq_true (List.all_eq_true.mp samplingScratchRegisters op (List.mem_of_getElem? found))

/-- The fixed instruction list has exactly the standalone execution with
the selected coefficient. The two reserved registers remain private. -/
theorem configurableAdditive_run (K n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ) :
    let supply := supplyRealParameter 2000 (10000*K : ℕ) ∘ supplyRealParameter 2001 0
    let configured := onlineStep (configurableAdditiveProgram 2000 2001) n m b T η G dec S ω
    let sampled := onlineStep (sampledRefreshProgram K) n m b T η G dec S ω
    configured^[ticks] (supply s) = supply (sampled^[ticks] s) := by
  let supply := supplyRealParameter 2000 (10000*K : ℕ) ∘ supplyRealParameter 2001 0
  let configured := onlineStep (configurableAdditiveProgram 2000 2001) n m b T η G dec S ω
  let sampled := onlineStep (sampledRefreshProgram K) n m b T η G dec S ω
  change configured^[ticks] (supply s) = supply (sampled^[ticks] s)
  induction ticks with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    let t := sampled^[k] s
    have l : (supply t).machine.rr 2000 = (10000*K : ℕ) := by simp [supply,supplyRealParameter]
    have z : (supply t).machine.rr 2001 = 0 := by simp [supply,supplyRealParameter,Function.update_apply]
    change configured (supply t) = supply (sampled t)
    rw [show configured (supply t) = sampled (supply t) from
      configurableAdditive_step K 2000 2001 n m b T η G dec S ω (supply t) l z]
    change sampled (supplyRealParameter 2000 _ (supplyRealParameter 2001 0 t)) =
      supplyRealParameter 2000 _ (supplyRealParameter 2001 0 (sampled t))
    rw [show sampled (supplyRealParameter 2000 _ (supplyRealParameter 2001 0 t)) =
        supplyRealParameter 2000 _ (sampled (supplyRealParameter 2001 0 t)) from
      onlineStep_unusedRealParameter _ n m b T η G dec S ω 2000 _ _
        (fun _ h => (sampledScratchUnused K _ h).1)]
    rw [show sampled (supplyRealParameter 2001 0 t) = supplyRealParameter 2001 0 (sampled t) from
      onlineStep_unusedRealParameter _ n m b T η G dec S ω 2001 0 t
        (fun _ h => (sampledScratchUnused K _ h).2)]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderLoopPhase.sampledRun {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (sampled : p.sampled = true) (tick : ℕ) :
    ((p.childStep tapes)^[tick]) p.seed = supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
      (supplyRealParameter 2001 0 (interaction (sampledRefreshProgram x.childStrength) x.n p.birth.length
        0 p.birth.length x.eta p.birth true (p.response tapes) (tapes p.slot) tick)) := by
  have zero : supplyRealParameter 2001 0 ({G := p.birth} : InteractionState) = {G := p.birth} := by
    have point : Function.update (fun _ : ℕ => (0 : ℝ)) 2001 0 = fun _ => 0 := by
      funext j
      simp [Function.update_apply]
    simp [supplyRealParameter, point]
  simpa only [ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, ExpanderLoopPhase.seed,
    sampled, if_true, Function.comp_apply, zero, interaction] using
    configurableAdditive_run x.childStrength x.n p.birth.length 0 p.birth.length
      x.eta p.birth true (p.response tapes) (tapes p.slot) ({G := p.birth} : InteractionState) tick

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

def yieldAddress : OnlineInstruction × ℕ → Option ℕ
  | (.yield, pc) => some pc
  | _ => none

theorem configurableYieldAddresses :
    (configurableAdditiveProgram 2000 2001).zipIdx.filterMap yieldAddress =
    [(exactEntryPrefix 0).length + exactStorageYieldAddress, 1270] := by
  rfl

/-- The configured program's only yields are those of the exact and
sampled branches, so the saved continuation identifies the branch. -/
theorem expanderConfiguredYieldAddress (pc : ℕ)
    (hYield : (configurableAdditiveProgram 2000 2001)[pc]? = some .yield) :
    pc = (exactEntryPrefix 0).length + exactStorageYieldAddress ∨ pc = 1270 := by
  obtain ⟨inside, atYield⟩ := List.getElem?_eq_some_iff.mp hYield
  have position : ∃ x ∈ (configurableAdditiveProgram 2000 2001).zipIdx,
      x = (.yield, pc) :=
    List.exists_mem_zipIdx'.mpr ⟨pc, inside, congrArg (fun op => (op, pc)) atYield⟩
  obtain ⟨x, mem, hEq⟩ := position
  subst x
  have found : pc ∈ (configurableAdditiveProgram 2000 2001).zipIdx.filterMap yieldAddress :=
    List.mem_filterMap.mpr ⟨(.yield, pc), mem, rfl⟩
  rw [configurableYieldAddresses] at found
  simpa using found

/-- Supplying the coefficient changes only two real assignments.
In particular, it leaves every yield fetch unchanged. -/
theorem expanderConfiguredYield_to_raw (K pc : ℕ)
    (yielded : (configurableAdditiveProgram 2000 2001)[pc]? = some .yield) :
    (sampledRefreshProgram K)[pc]? = some .yield := by
  have room126 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).1).1
  have room316 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).2).1
  by_cases first : pc = 126
  · subst pc
    simp only [configurableAdditiveProgram, List.getElem?_set_ne (by decide : 316 ≠ 126),
      List.getElem?_set_self room126] at yielded
    cases yielded
  by_cases second : pc = 316
  · subst pc
    unfold configurableAdditiveProgram at yielded
    rw [List.getElem?_set_self (by simpa only [List.length_set] using room316)] at yielded
    cases yielded
  rw [← sampledStrength_replace K]
  simpa only [configurableAdditiveProgram, List.getElem?_set_ne (Ne.symm first),
    List.getElem?_set_ne (Ne.symm second)] using yielded

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxRecDepth 16384

set_option maxHeartbeats 850000

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- The saved continuation above the clipped target can only come from
the genuine sampled yield. -/
theorem expanderLoop_sampledTarget_iff {x : ExpanderLoopInput} {p : ExpanderLoopPhase x}
    (tapes : x.Tapes) (mode : p.sampled = true)
    (yielded : p.program[(p.child tapes).machine.pc]? = some .yield) :
    expanderCoordinatorClippedTarget x.D x.q x.strength <
      schedulerChildEntry p.entry p.program ((p.child tapes).machine.pc + 1) ↔
    (p.child tapes).machine.pc = 1270 := by
  have hYield : (configurableAdditiveProgram 2000 2001)[(p.child tapes).machine.pc]? = some .yield :=
    by simpa only [ExpanderLoopPhase.program, mode, if_true] using yielded
  have strict : schedulerChildEntry 0 (configurableAdditiveProgram 2000 2001)
      ((exactEntryPrefix 0).length + exactStorageYieldAddress + 1) <
      schedulerChildEntry 0 (configurableAdditiveProgram 2000 2001) 1271 := by decide
  rcases expanderConfiguredYieldAddress _ hYield with exactPC | sampledPC
  · rw [exactPC]
    have diff : (exactEntryPrefix 0).length + exactStorageYieldAddress ≠ 1270 := by decide
    simp only [expanderCoordinatorClippedTarget, ExpanderLoopPhase.entry, ExpanderLoopPhase.program,
      mode, if_true, lt_self_iff_false, diff]
  · rw [sampledPC]
    simp only [eq_self, iff_true, expanderCoordinatorClippedTarget, ExpanderLoopPhase.entry, ExpanderLoopPhase.program,
      mode, if_true, schedulerChildEntry, Nat.add_lt_add_iff_left]
    simpa only [schedulerChildEntry, Nat.zero_add] using strict

/-- Clipping to probability one is checked using the audited exact
branch, including the bounded position of its yield. -/
theorem expanderLoop_clippedAtCallback {x : ExpanderLoopInput} {p : ExpanderLoopPhase x}
    {tapes : x.Tapes} (mode : p.sampled = true)
    (valid : ValidGraph x.n p.birth) (unit : UnweightedInput p.birth) (eta : 0 < x.eta)
    (clipped : budgetSamplingRate x.childStrength p.birth.length x.eta
      (initialMaxDegree x.n p.birth) = 1)
    (opened : (p.child tapes).done = false) (live : (p.child tapes).machine.halted = false)
    (yielded : p.program[(p.child tapes).machine.pc]? = some .yield) :
    (readOutput (p.child tapes).machine).Perm (p.child tapes).G ∧
      ¬expanderCoordinatorClippedTarget x.D x.q x.strength <
        schedulerChildEntry p.entry p.program ((p.child tapes).machine.pc + 1) := by
  let raw := interaction (sampledRefreshProgram x.childStrength) x.n p.birth.length 0 p.birth.length
    x.eta p.birth true (p.response tapes) (tapes p.slot) p.childTick
  have run : p.child tapes = supplyRealParameter 2000 ((10000*x.childStrength : ℕ) : ℝ)
      (supplyRealParameter 2001 0 raw) := p.sampledRun tapes mode p.childTick
  have doneRaw : raw.done = false := (congrArg InteractionState.done run).symm.trans opened
  have liveRaw : raw.machine.halted = false := (congrArg (fun s : InteractionState => s.machine.halted) run).symm.trans live
  have fetched : (sampledRefreshProgram x.childStrength)[raw.machine.pc]? = some .yield := by
    apply expanderConfiguredYield_to_raw
    simpa only [run, supplyRealParameter, ExpanderLoopPhase.program, mode, if_true] using yielded
  have short := expanderClipped_pc_bound x.childStrength x.n p.birth.length p.birth.length x.eta
    p.birth (p.response tapes) (tapes p.slot) valid le_rfl unit eta clipped p.childTick
  have exactOut := (expanderClippedCheckpoint x.childStrength x.n p.birth.length p.birth.length x.eta
    p.birth (p.response tapes) (tapes p.slot) valid le_rfl unit eta clipped p.childTick doneRaw liveRaw fetched).2
  refine ⟨by rw [run]; exact exactOut, ?_⟩
  rw [expanderLoop_sampledTarget_iff tapes mode yielded]
  have pc := congrArg (fun s : InteractionState => s.machine.pc) run
  change (p.child tapes).machine.pc = raw.machine.pc at pc
  change raw.machine.pc < 201 at short
  rw [pc]
  exact Nat.ne_of_lt (short.trans_le (by decide : 201 ≤ 1270))

end AdaptiveRefresh.Main.Reduction

theorem solution : type_of% @AdaptiveRefresh.Main.Reduction.expanderLoop_clippedAtCallback :=
  @AdaptiveRefresh.Main.Reduction.expanderLoop_clippedAtCallback
