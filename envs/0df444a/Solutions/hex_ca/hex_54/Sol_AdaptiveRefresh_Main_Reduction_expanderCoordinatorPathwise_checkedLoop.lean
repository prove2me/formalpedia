-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expanderCoordinatorPathwise_checkedLoop
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-13T01:04:39.16996+00:00
-- url     : https://prove2.me/submissions/d8ca81d6-4386-4583-9232-189533299a7d

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
import Theorems.hex_f7.hex_00.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_chooseBudget
import Theorems.hex_d4.hex_fe.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_clippedAtCallback
import Theorems.hex_0c.hex_06.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_initialFresh
import Theorems.hex_7d.hex_ed.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_restartChecked
import Theorems.hex_36.hex_1b.Thm_AdaptiveRefresh_Main_Reduction_expander_routed_activation
import Theorems.hex_64.hex_ec.Thm_AdaptiveRefresh_Main_RAMImplementation_exactStorage_ready_from_dispatch
import Theorems.hex_de.hex_f1.Thm_AdaptiveRefresh_Main_RAMImplementation_exactStorage_run_from_ready

set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace AdaptiveRefresh.Main.Reduction

theorem storeLogArenaCode_length : storeLogArenaCode.length = 28 := rfl

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main

theorem exactStorage_run_terminates (n m T : ℕ) (eta : ℝ) (G : Graph)
    (S : Strategy) (tape : ℕ → ℝ) (valid : ValidGraph n G) (unit : ∀ e ∈ G, e.weight = 1) :
    ∃ k ≤ 11 + 22 * G.length + 27 * T,
      let s := interaction exactStorageOnlineProgram n m 0 T eta G true S tape k
      s.done = true ∧ s.outputs ≠ [] ∧
        ∀ j o, s.outputs[j]? = some o →
          o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = 11 + 22 * G.length + 27 * j := by
  let seed : InteractionState := {G := G}
  let step := onlineStep exactStorageOnlineProgram n m 0 T eta G true S tape
  let start := 10 + 22 * G.length
  let first := step^[start] seed
  obtain ⟨ready, graph, empty, work⟩ := RAMImplementation.exactStorage_ready_from_dispatch
    n m T eta G S tape seed rfl rfl rfl rfl rfl rfl valid unit
  obtain ⟨k, bound, done, _, nonempty, frames⟩ := RAMImplementation.exactStorage_run_from_ready
    n m T (3 * G.length + 1) eta G S tape first ready valid graph empty
  refine ⟨k + start, by dsimp [start]; omega, ?_⟩
  have run : interaction exactStorageOnlineProgram n m 0 T eta G true S tape (k + start) =
      step^[k] first := by
    simp only [interaction, step, first, seed, Function.iterate_add_apply]
  dsimp only
  rw [run]
  refine ⟨done, nonempty, ?_⟩
  intro j o h
  obtain ⟨sub, perm, timing⟩ := frames j o h
  change first.work = seed.work + 10 + 22 * G.length at work
  have zero : seed.work = 0 := rfl
  refine ⟨sub, perm, ?_⟩
  omega

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main.Reduction

noncomputable def deliverDeletionIDs (n m : ℕ) (G : Graph) :
    List ℕ → Option Graph
  | [] => some G
  | id :: ids => do
    let next ← deliver n m 0 true G ([1, id], [])
    deliverDeletionIDs n m next ids

theorem deliverDeletionIDs_singleton (n m : ℕ) (G : Graph) (id : ℕ) :
    deliverDeletionIDs n m G [id] = deliver n m 0 true G ([1, id], []) := by
  simp only [deliverDeletionIDs]
  cases deliver n m 0 true G ([1, id], []) <;> rfl

theorem deliver_one_deletion {n m id : ℕ} {G H : Graph}
    (hG : ValidGraph n G) (h : deliver n m 0 true G ([1, id], []) = some H) :
    ValidGraph n H ∧ H.length + 1 = G.length := by
  simp only [deliver] at h
  split at h
  · rename_i hLive
    obtain ⟨edge, he, hid⟩ := hLive
    have hmem : id ∈ G.map Edge.id := List.mem_map.mpr ⟨edge, he, hid⟩
    have hCount : (G.map Edge.id).count id = 1 := by
      rw [List.Nodup.count hG.1, if_pos hmem]
    rw [List.count_eq_length_filter, List.filter_map, List.length_map] at hCount
    change (G.filter fun e => e.id == id).length = 1 at hCount
    have hPredicate : (fun e : Edge => decide (e.id ≠ id)) = (fun e => e.id != id) := by
      funext e
      by_cases he : e.id = id <;> simp [he]
    rw [← Option.some.inj h, hPredicate]
    have hSub := List.filter_sublist (p := fun e : Edge => e.id != id) (l := G)
    refine ⟨⟨(hSub.map Edge.id).nodup hG.1, fun e he => hG.2 e (hSub.subset he)⟩, ?_⟩
    have hLength := List.length_eq_length_filter_add (l := G) (fun e => e.id != id)
    simpa only [bne, Bool.not_not, hCount] using hLength.symm
  · contradiction

/-- The charge for a successful batch is exactly the number of deleted edges. -/
theorem deliverDeletionIDs_length {n m : ℕ} {G H : Graph} {ids : List ℕ}
    (hG : ValidGraph n G) (h : deliverDeletionIDs n m G ids = some H) :
    ValidGraph n H ∧ H.length + ids.length = G.length := by
  induction ids generalizing G with
  | nil =>
    have heq : G = H := Option.some.inj h
    subst H
    exact ⟨hG, by simp⟩
  | cons id rest ih =>
    cases heq : deliver n m 0 true G ([1, id], []) with
    | none => simp [deliverDeletionIDs, heq] at h
    | some next =>
      obtain ⟨hNext, hLength⟩ := deliver_one_deletion hG heq
      have hRest : deliverDeletionIDs n m next rest = some H := by
        simpa [deliverDeletionIDs, heq] using h
      obtain ⟨hH, hTotal⟩ := ih hNext hRest
      exact ⟨hH, by simp only [List.length_cons]; omega⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory Filter

open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

theorem onlineStep_draws (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length] := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, inactive]
  · simp only [onlineStep, if_neg inactive]
    cases he : P[s.machine.pc]? with
    | none => exact Or.inl rfl
    | some op =>
      cases op with
      | uniform => exact Or.inr rfl
      | yield =>
        dsimp only
        split
        · exact Or.inl rfl
        · split <;> exact Or.inl rfl
      | _ => exact Or.inl rfl

theorem replayIndex_spec (isMatch : History → ℕ → Prop) (h : History)
    (hit : ∃ j, isMatch h j) : isMatch h (replayIndex isMatch h) := by
  classical
  exact (Nat.find_spec (replayHit_exists isMatch h)).elim id (fun hf => (hf.2 hit).elim)

theorem framePayload_length (G : Graph) :
    (G.flatMap fun e => [e.id,e.u,e.v]).length = 3*G.length := by
  induction G with
  | nil => simp
  | cons e es ih => simp [ih, Nat.mul_succ]

theorem countRecordedYields_last (fuel work : ℕ) (G : Graph) :
    countRecordedYields (fuel+1) (frameFields work G) = 1 := by
  unfold frameFields
  rw [countRecordedYields, ← framePayload_length G, List.drop_length]

theorem countRecordedYields_insert (fuel work id u v : ℕ) (G : Graph) (rest : List ℕ) :
    countRecordedYields (fuel+1) (frameFields work G ++ [0,id,u,v] ++ rest) =
      1 + countRecordedYields fuel rest := by
  simp [frameFields, countRecordedYields, ← framePayload_length G, List.append_assoc]

theorem countRecordedYields_delete (fuel work id : ℕ) (G : Graph) (rest : List ℕ) :
    countRecordedYields (fuel+1) (frameFields work G ++ [1,id] ++ rest) =
      1 + countRecordedYields fuel rest := by
  simp [frameFields, countRecordedYields, ← framePayload_length G, List.append_assoc]

theorem RecordedUpdatePrefix.append {k l : ℕ} {xs ys : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (hy : RecordedUpdatePrefix l ys) :
    RecordedUpdatePrefix (k+l) (xs++ys) := by
  induction hx with
  | empty => simpa using hy
  | insert work G id u v _ ih =>
    simpa only [List.append_assoc,Nat.succ_add] using RecordedUpdatePrefix.insert work G id u v ih
  | delete work G id _ ih =>
    simpa only [List.append_assoc,Nat.succ_add] using RecordedUpdatePrefix.delete work G id ih

theorem RecordedUpdatePrefix.snocInsert {k : ℕ} {xs : List ℕ} (hx : RecordedUpdatePrefix k xs)
    (work : ℕ) (G : Graph) (id u v : ℕ) :
    RecordedUpdatePrefix (k+1) (xs ++ frameFields work G ++ [0,id,u,v]) := by
  simpa only [List.append_nil,List.append_assoc] using
    hx.append (RecordedUpdatePrefix.insert work G id u v RecordedUpdatePrefix.empty)

theorem RecordedUpdatePrefix.snocDelete {k : ℕ} {xs : List ℕ} (hx : RecordedUpdatePrefix k xs)
    (work : ℕ) (G : Graph) (id : ℕ) :
    RecordedUpdatePrefix (k+1) (xs ++ frameFields work G ++ [1,id]) := by
  simpa only [List.append_nil,List.append_assoc] using
    hx.append (RecordedUpdatePrefix.delete work G id RecordedUpdatePrefix.empty)

theorem RecordedUpdatePrefix.length_ge {k : ℕ} {xs : List ℕ}
    (hx : RecordedUpdatePrefix k xs) : k ≤ xs.length := by
  induction hx with
  | empty => rfl
  | insert _ _ _ _ _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | delete _ _ _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil]; omega

theorem RecordedUpdatePrefix.count_snocFrame {k : ℕ} {xs : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (fuel work : ℕ) (G : Graph) (hfuel : k+1 ≤ fuel) :
    countRecordedYields fuel (xs ++ frameFields work G) = k+1 := by
  induction hx generalizing fuel with
  | empty =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simpa only [List.nil_append] using countRecordedYields_last f work G
  | @insert tw old id u v n tail ht ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [List.append_assoc _ tail, countRecordedYields_insert, ih f (by omega)]
    omega
  | @delete tw old id n tail ht ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [List.append_assoc _ tail, countRecordedYields_delete, ih f (by omega)]
    omega

def preYieldHistory (s : InteractionState) : History :=
  let out := readOutput s.machine
  (s.history.1 ++ [s.work+1,out.length] ++ out.flatMap (fun e => [e.id,e.u,e.v]),
    s.history.2.1 ++ out.map Edge.weight, s.history.2.2)

theorem childYieldCount_preYieldHistory {s : InteractionState}
    (h : RecordedUpdatePrefix s.outputs.length s.history.1) :
    childYieldCount (preYieldHistory s) = s.outputs.length+1 := by
  have hFrame : (preYieldHistory s).1 = s.history.1 ++ frameFields (s.work+1) (readOutput s.machine) := by
    simp [preYieldHistory,frameFields,List.append_assoc]
  unfold childYieldCount
  rw [hFrame]
  apply h.count_snocFrame
  have hl := h.length_ge
  simp [frameFields]
  omega

theorem onlineStep_liveYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield)
    (horizon : s.outputs.length+1 < T+1) (G' : Graph)
    (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G') :
    let h := preYieldHistory s
    let msg := S h
    onlineStep P n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with pc := s.machine.pc+1}
        work := s.work+1
        outputs := s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]
        G := G'
        message := msg
        history := (h.1 ++ msg.1,h.2.1 ++ msg.2,h.2.2)} := by
  have ht : ¬T+1 ≤ s.outputs.length+1 := Nat.not_le_of_lt horizon
  dsimp only [preYieldHistory] at hdelivered ⊢
  simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch,
    List.length_append,List.length_cons,List.length_nil,Nat.zero_add,ht,hdelivered]

theorem onlineStep_finalYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield)
    (hfinal : T+1 ≤ s.outputs.length+1 ∨ deliver n m b dec s.G (S (preYieldHistory s)) = none) :
    onlineStep P n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with pc := s.machine.pc+1}
        work := s.work+1
        outputs := s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]
        history := preYieldHistory s
        done := true} := by
  by_cases ht : T+1 ≤ s.outputs.length+1
  · simp [onlineStep,hd,hh,hfetch,ht,preYieldHistory]
  · have hnone := hfinal.resolve_left ht
    dsimp only [preYieldHistory] at hnone ⊢
    simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch,
      List.length_append,List.length_cons,List.length_nil,Nat.zero_add,ht,hnone]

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

theorem onlineStep_nonYield_done (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield) :
    (onlineStep P n m b T ε G dec S ω s).done = s.done := by
  by_cases hinactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,hinactive]
  · cases op <;> simp [onlineStep,hinactive,hfetch] at hny ⊢

theorem onlineStep_nonYield_fields (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield) :
    let u := onlineStep P n m b T ε G dec S ω s
    u.G = s.G ∧ u.work = s.work+1 ∧ u.outputs = s.outputs ∧
      u.message = s.message ∧ u.history.1 = s.history.1 := by
  cases op <;> simp [onlineStep,hd,hh,hfetch] at hny ⊢

theorem RecordedUpdatePrefix.after_liveYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (h : RecordedUpdatePrefix s.outputs.length s.history.1)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some .yield) (horizon : s.outputs.length+1 < T+1)
    (G' : Graph) (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G')
    (hshape : (∃ i u v, (S (preYieldHistory s)).1 = [0,i,u,v]) ∨
      ∃ i, (S (preYieldHistory s)).1 = [1,i]) :
    let t := onlineStep P n m b T ε G dec S ω s
    RecordedUpdatePrefix t.outputs.length t.history.1 := by
  dsimp only
  rw [onlineStep_liveYield P n m b T ε G dec S ω s hd hh hf horizon G' hdelivered]
  have hFrame : (preYieldHistory s).1 = s.history.1 ++ frameFields (s.work+1) (readOutput s.machine) := by
    simp [preYieldHistory,frameFields,List.append_assoc]
  change RecordedUpdatePrefix (s.outputs ++ [_]).length ((preYieldHistory s).1 ++ (S (preYieldHistory s)).1)
  rw [hFrame,List.length_append]
  rcases hshape with ⟨i,u,v,hm⟩ | ⟨i,hm⟩
  · rw [hm]
    exact h.snocInsert (s.work+1) (readOutput s.machine) i u v
  · rw [hm]
    exact h.snocDelete (s.work+1) (readOutput s.machine) i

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

theorem expanderDeliveredDeletion {n m b : ℕ} {G next : Graph} {msg : EncodedUpdate}
    (h : deliver n m b true G msg = some next) :
    ∃ id, msg = ([1, id], []) ∧ deliver n m b true G ([1, id], []) = some next := by
  unfold deliver at h
  split at h
  · simp at h
  · rename_i id
    exact ⟨id, rfl, by unfold deliver; exact h⟩
  · simp at h

/-- An outer yield publishes exactly one checkpoint. It either ends the
game or delivers exactly one deletion, decreasing the live graph size.
In either case publication consumes no random draws. -/
theorem expanderPublicYield_step (P : OnlineProgram) (n m T : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (tape : ℕ → ℝ) (s : InteractionState)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) (hValid : ValidGraph n s.G) :
    let t := onlineStep P n m 0 T eps G true S tape s
    t.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      t.work = s.work + 1 ∧ t.history.2.2 = s.history.2.2 ∧
      t.machine = {s.machine with pc := s.machine.pc + 1} ∧
      (t.done = true ∨ ∃ id, t.done = false ∧ t.message = ([1, id], []) ∧
        deliver n m 0 true s.G ([1, id], []) = some t.G ∧
        ValidGraph n t.G ∧ t.G.length + 1 = s.G.length) := by
  let H := readOutput s.machine
  let history : History :=
    (s.history.1 ++ ((s.work + 1) :: H.length :: H.flatMap (fun e => [e.id, e.u, e.v])),
      s.history.2.1 ++ H.map Edge.weight, s.history.2.2)
  have hOutput := onlineStep_yield_outputs P n m 0 T eps G true S tape s hDone hLive hYield
  dsimp only
  refine ⟨hOutput, ?_⟩
  simp only [onlineStep, hDone, hLive, Bool.false_eq_true, or_self, if_false, hYield]
  split
  · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · rename_i next hDeliver
      obtain ⟨id, hMessage, hDel⟩ := expanderDeliveredDeletion hDeliver
      have hDelivery : deliverDeletionIDs n m s.G [id] = some next := by
        rw [deliverDeletionIDs_singleton, hDel]
      obtain ⟨hValid', hLength⟩ := deliverDeletionIDs_length hValid hDelivery
      have hSize : next.length + 1 = s.G.length := by simpa using hLength
      exact ⟨rfl, rfl, rfl, Or.inr ⟨id, rfl, hMessage, hDel, hValid', hSize⟩⟩

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

theorem contextAddress_injective {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂) :
    c₁ = c₂ ∧ a₁ = a₂ := by
  have hmod := congrArg (fun x => x % 2 ^ bits) h
  have hctx : c₁ = c₂ := by
    simpa [contextAddress, Nat.add_mod, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] using hmod
  subst c₂
  have hmul : a₁ * 2 ^ bits = a₂ * 2 ^ bits := Nat.add_right_cancel h
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity) hmul⟩

noncomputable def addressStep (tail : List ArithmeticInstruction) :
    ArithmeticState → ArithmeticState :=
  arithmeticStep (contextAddressCode ++ tail)

def addressReady (s : ArithmeticState) (left acc ctx : ℕ) : Prop :=
  s.pc = 4 ∧ s.halted = false ∧ s.nr 3 = left ∧ s.nr 4 = acc ∧
    s.nr 1 = ctx ∧ s.nr 5 = 0 ∧ s.nr 6 = 1

theorem addressInit (tail : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    let t := (addressStep tail)^[4] s
    addressReady t (s.nr 2) (s.nr 0) (s.nr 1) ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  simp [addressReady, addressStep, contextAddressCode, arithmeticStep, hpc, hh,
    Function.iterate_succ_apply']

theorem addressDouble {tail : List ArithmeticInstruction} {s : ArithmeticState} {k acc ctx : ℕ}
    (hs : addressReady s (k + 1) acc ctx) :
    let t := (addressStep tail)^[4] s
    addressReady t k (2 * acc) ctx ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧
      t.rr = s.rr := by
  obtain ⟨hpc, hh, hLeft, hAcc, hCtx, hZero, hOne⟩ := hs
  simp [addressStep, contextAddressCode, addressReady, arithmeticStep, hpc, hh, hLeft, hAcc,
    hCtx, hZero, hOne, Function.iterate_succ_apply']
  omega

theorem addressFinish {tail : List ArithmeticInstruction} {s : ArithmeticState} {acc ctx : ℕ}
    (hs : addressReady s 0 acc ctx) :
    let t := (addressStep tail)^[2] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = acc + ctx ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  obtain ⟨hpc, hh, hLeft, hAcc, hCtx, hZero, _⟩ := hs
  simp [addressStep, contextAddressCode, arithmeticStep, hpc, hh, hLeft, hAcc, hCtx,
    hZero, Function.iterate_succ_apply']

theorem addressLoop (k : ℕ) {tail : List ArithmeticInstruction}
    {s : ArithmeticState} {acc ctx : ℕ}
    (hs : addressReady s k acc ctx) :
    let t := (addressStep tail)^[4 * k + 2] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress k ctx acc ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  induction k generalizing s acc with
  | zero => simpa [contextAddress] using addressFinish hs
  | succ k ih =>
    let u := (addressStep tail)^[4] s
    obtain ⟨hu, hn, hr, hReg, hReal⟩ := addressDouble (tail := tail) hs
    obtain ⟨hpc, hh, hacc, hnm, hrm, hnr, hrr⟩ := ih (s := u) (acc := 2 * acc) hu
    have htime : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by omega
    rw [htime, Function.iterate_add_apply]
    refine ⟨hpc, hh, ?_, hnm.trans hn, hrm.trans hr, hnr.trans hReg, hrr.trans hReal⟩
    rw [hacc]
    simp only [contextAddress, pow_succ]
    ring

/-- The address calculation costs four steps per bit of the context
stride and leaves both banks untouched. -/
theorem contextAddressCode_correct (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  let u := (addressStep tail)^[4] s
  obtain ⟨hu, hn, hr, hReg, hReal⟩ := addressInit tail s hpc hh
  obtain ⟨ht, hth, hAddr, hnm, hrm, hnr, hrr⟩ := addressLoop (s.nr 2) (s := u) hu
  change let t := (addressStep tail)^[4 * s.nr 2 + 6] s; _
  have htime : 4 * s.nr 2 + 6 = (4 * s.nr 2 + 2) + 4 := by omega
  rw [htime, Function.iterate_add_apply]
  exact ⟨ht, hth, hAddr, hnm.trans hn, hrm.trans hr, hnr.trans hReg, hrr.trans hReal⟩

/-- A physical store updates precisely the addressed cell in the selected
context and leaves the other contexts' views unchanged. -/
theorem contextBank_update {A : Type*} (bank : ℕ → A)
    {bits ctx address other : ℕ} (hctx : ctx < 2 ^ bits) (hOther : other < 2 ^ bits)
    (value : A) (i : ℕ) :
    Function.update bank (contextAddress bits ctx address) value (contextAddress bits other i) =
      if other = ctx ∧ i = address then value else bank (contextAddress bits other i) := by
  by_cases h : other = ctx ∧ i = address
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h, Function.update_of_ne]
    exact fun heq => h (contextAddress_injective hOther hctx heq)

theorem addressStep_frame (s : ArithmeticState) (reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg) :
    (addressStep [] s).nr reg = s.nr reg ∧ (addressStep [] s).rr = s.rr := by
  have h3 : reg ≠ 3 := by omega
  have h4 : reg ≠ 4 := by omega
  have h5 : reg ≠ 5 := by omega
  have h6 : reg ≠ 6 := by omega
  by_cases hh : s.halted = true
  · simp [addressStep, arithmeticStep, hh]
  · cases hi : contextAddressCode[s.pc]? with
    | none => simp [addressStep, arithmeticStep, hh, hi]
    | some step =>
      have hm := List.mem_of_getElem? hi
      simp only [contextAddressCode, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [addressStep, arithmeticStep, hh, hi, h3, h4, h5, h6]

theorem contextAddressCode_registers (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg) :
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr := by
  change let t := (addressStep [])^[steps] s; _
  induction steps with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    change ((addressStep [])^[k + 1] s).nr reg = s.nr reg ∧
      ((addressStep [])^[k + 1] s).rr = s.rr
    rw [Function.iterate_succ_apply']
    obtain ⟨hn, hReal⟩ := addressStep_frame ((addressStep [])^[k] s) reg hr
    exact ⟨hn.trans ih.1, hReal.trans ih.2⟩

theorem contextMemoryCode_access (realBank store : Bool) (u : ArithmeticState)
    (hpc : u.pc = 9) (hh : u.halted = false) :
    let t := arithmeticStep (contextMemoryCode realBank store) u
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then u.nm (u.nr 4) else u.nr 7) ∧
      t.rr 7 = (if realBank && !store then u.rm (u.nr 4) else u.rr 7) ∧
      t.nm = (if !realBank && store then Function.update u.nm (u.nr 4) (u.nr 7) else u.nm) ∧
      t.rm = (if realBank && store then Function.update u.rm (u.nr 4) (u.rr 7) else u.rm) := by
  cases realBank <;> cases store <;>
    simp [arithmeticStep, contextMemoryCode, contextAccess, contextAddressCode, hpc, hh]

theorem contextMemoryCode_correct (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm) := by
  let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
  let u := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 6] s
  obtain ⟨hpc', hh', ha, hn, hr, hReg, hReal⟩ :=
    contextAddressCode_correct [contextAccess realBank store] s hpc hh
  change u.pc = 9 at hpc'
  change u.halted = false at hh'
  change u.nr 4 = a at ha
  change u.nm = s.nm at hn
  change u.rm = s.rm at hr
  change u.nr 7 = s.nr 7 at hReg
  change u.rr = s.rr at hReal
  have htime : 4 * s.nr 2 + 7 = (4 * s.nr 2 + 6) + 1 := by omega
  rw [htime, Function.iterate_succ_apply']
  have hAccess := contextMemoryCode_access realBank store u hpc' hh'
  simpa only [ha, hn, hr, hReg, hReal] using hAccess

theorem capacity_lt_two_pow_bits (capacity : ℕ) : capacity < 2 ^ capacityBits capacity := by
  by_cases h : capacity = 0
  · simp [h, capacityBits]
  · exact (Nat.log2_lt h).mp (by simp [capacityBits, h])

def capacityCounter (s : ArithmeticState) (capacity exponent : ℕ) (accuracy : ℝ) : Prop :=
  s.pc = 5 ∧ s.halted = false ∧ s.nr 0 = capacity ∧ s.nr 1 = 2 ^ exponent ∧
    s.nr 2 = exponent ∧ s.nr 3 = 1 ∧ s.rr 1 = 1 ∧ s.rr 2 = exponent ∧ s.rr 0 = accuracy

theorem capacityBits_init (s : ArithmeticState) (hpc : s.pc = 0)
    (hh : s.halted = false) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5] s) (s.nr 0) 0 (s.rr 0) := by
  simp [capacityCounter, capacityBitsCode, arithmeticStep, hpc, hh, Function.iterate_succ_apply']

theorem capacityBits_double {s : ArithmeticState} {m j : ℕ} {accuracy : ℝ}
    (hs : capacityCounter s m j accuracy) (hle : 2 ^ j ≤ m) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5] s) m (j + 1) accuracy := by
  obtain ⟨hpc, hh, hM, hp, hexp, hu, hru, hrexp, hAccuracy⟩ := hs
  simp [capacityCounter, capacityBitsCode, arithmeticStep, hpc, hh, hM, hp, hexp, hu,
    hru, hrexp, hAccuracy, hle, pow_succ, Function.iterate_succ_apply']
  omega

theorem capacityBits_count (s : ArithmeticState) (hpc : s.pc = 0)
    (hh : s.halted = false) (j : ℕ) (hj : j ≤ capacityBits (s.nr 0)) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5 * j + 5] s) (s.nr 0) j (s.rr 0) := by
  induction j with
  | zero => simpa using capacityBits_init s hpc hh
  | succ j ih =>
    have hM : s.nr 0 ≠ 0 := by
      intro hz
      simp [capacityBits, hz] at hj
    have hleLog : j ≤ (s.nr 0).log2 := by
      simpa [capacityBits, hM] using hj
    have hle := (Nat.le_log2 hM).mp hleLog
    have htime : 5 * (j + 1) + 5 = 5 + (5 * j + 5) := by omega
    rw [htime, Function.iterate_add_apply]
    exact capacityBits_double (ih (Nat.le_of_succ_le hj)) hle

theorem capacityBitsCode_correct (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let b := capacityBits (s.nr 0)
    let t := (arithmeticStep capacityBitsCode)^[5 * b + 6] s
    t.pc = 10 ∧ t.halted = false ∧ t.nr 2 = b ∧ t.rr 2 = (b : ℝ) ∧ t.rr 0 = s.rr 0 := by
  let b := capacityBits (s.nr 0)
  let u := (arithmeticStep capacityBitsCode)^[5 * b + 5] s
  have hu : capacityCounter u (s.nr 0) b (s.rr 0) := capacityBits_count s hpc hh b le_rfl
  obtain ⟨hpc', hh', hM, hp, hexp, _, _, hr, hAccuracy⟩ := hu
  have hn : ¬2 ^ b ≤ s.nr 0 := not_le.mpr (capacity_lt_two_pow_bits _)
  have htime : 5 * b + 6 = (5 * b + 5) + 1 := by omega
  have hRun : (arithmeticStep capacityBitsCode)^[5 * b + 6] s =
      arithmeticStep capacityBitsCode u := by
    rw [htime, Function.iterate_succ_apply']
  have hExit (v : ArithmeticState)
      (hvpc : v.pc = 5) (hvh : v.halted = false) (hBranch : ¬v.nr 1 ≤ v.nr 0) :
      let t := arithmeticStep capacityBitsCode v
      t.pc = 10 ∧ t.halted = false ∧ t.nr 2 = v.nr 2 ∧ t.rr 2 = v.rr 2 ∧
        t.rr 0 = v.rr 0 := by
    simp [arithmeticStep, capacityBitsCode, hvpc, hvh, hBranch]
  have hBranch : ¬u.nr 1 ≤ u.nr 0 := by simpa only [hp, hM] using hn
  change ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).pc = 10 ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).halted = false ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).nr 2 = b ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).rr 2 = (b : ℝ) ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).rr 0 = s.rr 0
  rw [hRun]
  simpa only [hexp, hr, hAccuracy] using hExit u hpc' hh' hBranch

theorem contextBankView_store {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address other : ℕ}
    (hContext : context < 2 ^ bits) (hOther : other < 2 ^ bits) :
    contextBankView (Function.update bank (contextAddress bits context (offset + address)) value)
        offset bits other =
      if other = context then Function.update (contextBankView bank offset bits other) address value
      else contextBankView bank offset bits other := by
  funext i
  simp only [contextBankView, contextBank_update bank hContext hOther value, Nat.add_left_cancel_iff]
  by_cases h : other = context <;> simp [h, Function.update_apply, contextBankView]

theorem contextBankView_store_prefix {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address i : ℕ} (hi : i < offset) :
    Function.update bank (contextAddress bits context (offset + address)) value i = bank i := by
  apply Function.update_of_ne
  have hpow : 1 ≤ (2 : ℕ) ^ bits := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLow : offset ≤ contextAddress bits context (offset + address) := by
    unfold contextAddress
    have := Nat.mul_le_mul_left (offset + address) hpow
    omega
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def shiftPC (base : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := base + s.pc}

theorem relocateBranch_step (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc < block.length) :
    arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hGet : (leading ++ block.map (relocateBranch leading.length) ++ trailing)[leading.length + s.pc]? =
      some (relocateBranch leading.length block[s.pc]) := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  simp only [List.append_assoc] at hGet
  by_cases h : s.halted = true
  · simp [arithmeticStep, shiftPC, h]
  · have hh : s.halted = false := Bool.eq_false_iff.mpr h
    have hCore := List.getElem?_eq_getElem hpc
    generalize hOp : block[s.pc] = op at hGet hCore
    cases op <;> simp [arithmeticStep, shiftPC, hh, hGet, hCore, relocateBranch, Nat.add_assoc] <;>
      split <;> simp_all

/-- Relocation preserves the exact number of arithmetic steps up to the
first exit from the block. The exit program counter is relocated too. -/
theorem relocateBranch_run (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self i)))]
    exact relocateBranch_step leading block trailing _ (hpc i (Nat.lt_succ_self i))

theorem embeddedCore_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (decode : OnlineInstruction → ArithmeticInstruction)
    (hDecode : ∀ op, decode (.core op) = op) (s : ArithmeticState) (hpc : s.pc < block.length) :
    arithmeticStep ((embedCoreBlock leading block trailing).map decode)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hMap : (embedCoreBlock leading block trailing).map decode =
      leading.map decode ++ block.map (relocateBranch leading.length) ++ trailing.map decode := by
    simp [embedCoreBlock, List.map_map, Function.comp_def, hDecode]
  rw [hMap]
  simpa only [List.length_map] using
    relocateBranch_step (leading.map decode) block (trailing.map decode) s hpc

theorem embedCoreBlock_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hdone : s.done = false) (hhalt : s.machine.halted = false)
    (hpc : s.machine.pc < block.length) :
    onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length (arithmeticStep block s.machine)
          work := s.work + 1} := by
  have hGet : (embedCoreBlock leading block trailing)[leading.length + s.machine.pc]? =
      some (.core (relocateBranch leading.length block[s.machine.pc])) := by
    rw [embedCoreBlock, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa), List.getElem?_map,
      List.getElem?_eq_getElem hpc]
    rfl
  unfold onlineStep
  simp only [shiftPC, hdone, hhalt, Bool.false_eq_true, or_self, if_false, hGet]
  congr 1
  have hState : ({
      pc := leading.length + s.machine.pc
      nr := s.machine.nr
      rr := s.machine.rr
      nm := s.machine.nm
      rm := s.machine.rm} : ArithmeticState) = shiftPC leading.length s.machine := by
    simp [shiftPC, hhalt]
  rw [hState]
  exact embeddedCore_step leading block trailing _ (fun _ => rfl) s.machine hpc

/-- The mission counts one unit of work per relocated core instruction.
The input graph, transcript, and output history are preserved by the block. -/
theorem embedCoreBlock_run (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).pc < block.length)
    (hhalt : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω)^[steps]
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
          work := s.work + steps} := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self steps)))
      (fun j hj => hhalt j (hj.trans (Nat.lt_succ_self steps)))]
    exact embedCoreBlock_step leading block trailing n m b T ε G decremental S ω
      {s with machine := (arithmeticStep block)^[steps] s.machine, work := s.work + steps}
      hdone (hhalt steps (Nat.lt_succ_self steps)) (hpc steps (Nat.lt_succ_self steps))

theorem arithmeticRun_halted (block : List ArithmeticInstruction) (s : ArithmeticState)
    (hh : s.halted = true) (k : ℕ) : (arithmeticStep block)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, arithmeticStep, hh]

theorem arithmeticRun_live_prefix (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false := by
  intro i hi
  cases hflag : ((arithmeticStep block)^[i] s).halted with
  | false => rfl
  | true =>
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply,
      arithmeticRun_halted _ _ hflag] at h
    simp [hflag] at h

theorem arithmeticRun_live_addresses (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length := by
  have hprefix := arithmeticRun_live_prefix block s steps h
  intro i hi
  by_contra! hout
  have hnext := hprefix (i+1) hi
  rw [Function.iterate_succ_apply'] at hnext
  simp [arithmeticStep, hprefix i hi.le, List.getElem?_eq_none hout] at hnext

theorem relocateBranch_liveRun (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) :=
  relocateBranch_run leading block trailing s steps (arithmeticRun_live_addresses block s steps h)

/-- A certified live final state suffices to embed the whole block.
Leaving the local instruction list earlier would have halted the machine. -/
theorem embedCoreBlock_liveRun (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps} := by
  have hprefix := arithmeticRun_live_prefix block s.machine steps hlive
  apply embedCoreBlock_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdone
  · exact arithmeticRun_live_addresses block s.machine steps hlive
  · exact fun i hi => hprefix i hi.le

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

theorem storeLogArena_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep storeLogArenaCode)^[2*(4*s.nr 2+6)+10] s
    t.pc = 28 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ t.nr 40 = t.nr 38 ∧
      t.nr 41 = 8*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr := by
  let f := arithmeticStep storeLogArenaCode
  let ticks := 4*s.nr 2+6
  let front : List ArithmeticInstruction := [.natConst 0 1]
  let tail := logPointerSetup ++ contextAddressCode.map (relocateBranch 16) ++
    [.natSub 38 4 1] ++ resetStoreLogCode
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 0 1}
  have first : f s = shiftPC 1 u := by
    simp [f,storeLogArenaCode,u,shiftPC,arithmeticStep,hp,hl]
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  obtain ⟨pos,live,addr,nat,real,_,rr⟩ := contextAddressCode_correct [] u rfl hl
  simp only [List.append_nil,show u.nr 2 = s.nr 2 by simp [u]] at pos live addr nat real rr
  change v.pc = 9 at pos
  change v.halted = false at live
  have regs (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 7 ≤ j) : v.nr j = s.nr j := by
    have h0 : j ≠ 0 := by omega
    simpa [u,h0] using (contextAddressCode_registers u ticks j (by omega)).1
  have physical : v.nr 4 = 2^s.nr 2+s.nr 1 := by
    change v.nr 4 = _ at addr
    rw [addr]
    simp [u,contextAddress]
  have calcStride := relocateBranch_liveRun front contextAddressCode tail u ticks live
  change f^[ticks] (shiftPC 1 u) = shiftPC 1 v at calcStride
  let w : ArithmeticState := {v with
    pc := 0
    nr := Function.update (Function.update v.nr 41 (8*2^s.nr 2)) 0 (s.nr 56+5)}
  have setup : f^[6] (shiftPC 1 v) = shiftPC 16 w := by
    have stride : v.nr 4 - v.nr 1 = 2^s.nr 2 := by rw [physical,regs 1 (by simp),Nat.add_sub_cancel]
    have g0 : storeLogArenaCode[10]? = some (.natSub 41 4 1) := rfl
    have g1 : storeLogArenaCode[11]? = some (.natAdd 41 41 41) := rfl
    have g2 : storeLogArenaCode[12]? = some (.natAdd 41 41 41) := rfl
    have g3 : storeLogArenaCode[13]? = some (.natAdd 41 41 41) := rfl
    have g4 : storeLogArenaCode[14]? = some (.natConst 0 5) := rfl
    have g5 : storeLogArenaCode[15]? = some (.natAdd 0 56 0) := rfl
    simp [f,w,shiftPC,arithmeticStep,Function.iterate_succ_apply',
      pos,live,stride,regs 56 (by omega),g0,g1,g2,g3,g4,g5]
    funext j
    by_cases h0 : j = 0 <;> by_cases h41 : j = 41 <;> simp [h0,h41] <;> ring
  let before := front ++ contextAddressCode.map (relocateBranch 1) ++ logPointerSetup
  let after : List ArithmeticInstruction := [.natSub 38 4 1] ++ resetStoreLogCode
  let z := (arithmeticStep contextAddressCode)^[ticks] w
  have wb : w.nr 2 = s.nr 2 := by simp [w,regs 2 (by simp)]
  obtain ⟨pz,lz,az,nz,rz,_,rrz⟩ := contextAddressCode_correct [] w rfl live
  simp only [List.append_nil,wb] at pz lz az nz rz rrz
  change z.pc = 9 at pz
  change z.halted = false at lz
  have stored (j : ℕ) (safe : j < 3 ∨ 7 ≤ j) : z.nr j = w.nr j := by
    simpa only [wb] using (contextAddressCode_registers w (4*w.nr 2+6) j safe).1
  have value : z.nr 4-z.nr 1 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 := by
    have h : z.nr 4 = contextAddress (s.nr 2) (w.nr 1) (w.nr 0) := az
    rw [h,stored 1 (by omega)]
    simp [ledgerLogAddress,w,contextAddress]
  have calcPointer := relocateBranch_liveRun before contextAddressCode after w ticks lz
  change f^[ticks] (shiftPC 16 w) = shiftPC 16 z at calcPointer
  let destination := ledgerLogAddress (s.nr 2) (s.nr 56) 0
  have finish : f^[3] (shiftPC 16 z) = {z with
      pc := 28
      nr := Function.update (Function.update (Function.update z.nr 38 destination) 8 0) 40 destination} := by
    have g0 : storeLogArenaCode[25]? = some (.natSub 38 4 1) := rfl
    have g1 : storeLogArenaCode[26]? = some (.natConst 8 0) := rfl
    have g2 : storeLogArenaCode[27]? = some (.natAdd 40 38 8) := rfl
    simp [f,arithmeticStep,shiftPC,pz,lz,Function.iterate_succ_apply',value,destination,g0,g1,g2]
  change let t := f^[2*ticks+10] s; _
  dsimp only
  rw [show 2*ticks+10 = 3+(ticks+(6+(ticks+1))) by omega,
    Function.iterate_add_apply f 3 (ticks+(6+(ticks+1))),
    Function.iterate_add_apply f ticks (6+(ticks+1)),Function.iterate_add_apply f 6 (ticks+1),
    Function.iterate_add_apply f ticks 1,Function.iterate_one,first,calcStride,setup,calcPointer,finish]
  refine ⟨rfl,lz,?_,?_,?_,by simp [destination],by simp,?_,nz.trans nat,rz.trans real,rrz.trans rr⟩ <;>
    simp [w,stored,regs]

theorem ChildStoreTrace.append {s t u : ArithmeticState} {first second : List (Bool × ℕ)}
    (left : ChildStoreTrace s first t) (right : ChildStoreTrace t second u) :
    ChildStoreTrace s (first ++ second) u := by
  induction left with
  | nil => exact right
  | noStore hn hr _ ih => exact .noStore hn hr (ih right)
  | natural a v hn hr _ ih => exact .natural a v hn hr (ih right)
  | real a v hn hr _ ih => exact .real a v hn hr (ih right)

theorem ChildStoreTrace.outside {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (a : ℕ) :
    ((false,a) ∉ log → t.nm a = s.nm a) ∧
    ((true,a) ∉ log → t.rm a = s.rm a) := by
  induction h with
  | nil => simp
  | noStore nat real _ ih => simpa [nat,real] using ih
  | natural i v nat real _ ih =>
    constructor
    · intro outside
      have ne : a ≠ i := by
        intro eq
        subst i
        exact outside (by simp)
      rw [ih.1 (fun h => outside (List.mem_cons_of_mem _ h)),nat,Function.update_of_ne ne]
    · intro outside
      rw [ih.2 (fun h => outside (List.mem_cons_of_mem _ h)),real]
  | real i v nat real _ ih =>
    constructor
    · intro outside
      rw [ih.1 (fun h => outside (List.mem_cons_of_mem _ h)),nat]
    · intro outside
      have ne : a ≠ i := by
        intro eq
        subst i
        exact outside (by simp)
      rw [ih.2 (fun h => outside (List.mem_cons_of_mem _ h)),real,Function.update_of_ne ne]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem resumeDispatch_fetch (leading : List ArithmeticInstruction)
    (target : ℕ) (rest : List ℕ) :
    let p := leading ++ resumeDispatchCode leading.length (target :: rest)
    p[leading.length]? = some (.natConst 55 target) ∧
      p[leading.length + 1]? = some (.natBranch 54 55 (leading.length + 2) (leading.length + 3)) ∧
      p[leading.length + 2]? = some (.natBranch 55 54 target (leading.length + 3)) := by
  dsimp only
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [resumeDispatchCode]

theorem resumeDispatch_skip {p : List ArithmeticInstruction} {s : ArithmeticState}
    {pc target : ℕ} (hp : s.pc = pc) (hh : s.halted = false)
    (hSaved : target < s.nr 54)
    (h0 : p[pc]? = some (.natConst 55 target))
    (h1 : p[pc + 1]? = some (.natBranch 54 55 (pc + 2) (pc + 3))) :
    (arithmeticStep p)^[2] s =
      {s with pc := pc + 3, nr := Function.update s.nr 55 target} := by
  simp [Function.iterate_succ_apply', arithmeticStep, hp, hh, h0, h1, not_le.mpr hSaved]

theorem resumeDispatch_hit {p : List ArithmeticInstruction} {s : ArithmeticState}
    {pc target : ℕ} (hp : s.pc = pc) (hh : s.halted = false)
    (hSaved : s.nr 54 = target)
    (h0 : p[pc]? = some (.natConst 55 target))
    (h1 : p[pc + 1]? = some (.natBranch 54 55 (pc + 2) (pc + 3)))
    (h2 : p[pc + 2]? = some (.natBranch 55 54 target (pc + 3))) :
    (arithmeticStep p)^[3] s =
      {s with pc := target, nr := Function.update s.nr 55 target} := by
  simp [Function.iterate_succ_apply', arithmeticStep, hp, hh, h0, h1, h2, hSaved]

/-- When the saved continuation is in the table and all earlier entries
are smaller, each rejected entry costs two steps and the match costs three.
Runtime is bounded by the fixed program's dispatch table length. -/
theorem resumeDispatchCode_correct (leading : List ArithmeticInstruction) (before after : List ℕ)
    (target : ℕ) (s : ArithmeticState) (hp : s.pc = leading.length) (hh : s.halted = false)
    (hSaved : s.nr 54 = target) (hBefore : ∀ t ∈ before, t < target) :
    let p := leading ++ resumeDispatchCode leading.length (before ++ target :: after)
    let u := (arithmeticStep p)^[2 * before.length + 3] s
    u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
      u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r := by
  induction before generalizing leading s with
  | nil =>
    obtain ⟨h0, h1, h2⟩ := resumeDispatch_fetch leading target after
    have he := resumeDispatch_hit hp hh hSaved h0 h1 h2
    dsimp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
    rw [he]
    exact ⟨rfl, hh, rfl, rfl, rfl, fun r hr => Function.update_of_ne hr _ _⟩
  | cons head before ih =>
    let pc := leading.length
    let next := leading ++ [.natConst 55 head,
      .natBranch 54 55 (pc + 2) (pc + 3), .natBranch 55 54 head (pc + 3)]
    let p := leading ++ resumeDispatchCode pc (head :: (before ++ target :: after))
    let s' := {s with pc := pc + 3, nr := Function.update s.nr 55 head}
    obtain ⟨h0, h1, _⟩ := resumeDispatch_fetch leading head (before ++ target :: after)
    have hSmall : head < s.nr 54 := by rw [hSaved]; exact hBefore head (by simp)
    have hSkip : (arithmeticStep p)^[2] s = s' := resumeDispatch_skip hp hh hSmall h0 h1
    have hNext : next.length = pc + 3 := by simp [next, pc]
    have hSame : next ++ resumeDispatchCode next.length (before ++ target :: after) = p := by
      rw [hNext]
      simp [next, p, resumeDispatchCode, List.append_assoc]
    have hRun := ih next s' hNext.symm hh
      (by simp [s', hSaved]) (fun t ht => hBefore t (List.mem_cons_of_mem head ht))
    dsimp only at hRun
    rw [hSame] at hRun
    have hTime : 2 * (head :: before).length + 3 = (2 * before.length + 3) + 2 := by
      simp only [List.length_cons]
      omega
    change let u := (arithmeticStep p)^[2 * (head :: before).length + 3] s;
      u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
        u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r
    dsimp only
    rw [hTime, Function.iterate_add_apply, hSkip]
    obtain ⟨hPc, hLive, hNat, hReal, hRR, hReg⟩ := hRun
    refine ⟨hPc, hLive, hNat, hReal, hRR, fun r hr => (hReg r hr).trans ?_⟩
    exact Function.update_of_ne hr _ _

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem op_length (entry : ℕ → ℕ) (coordinator pc : ℕ) (op : OnlineInstruction) :
    (schedulerChildOp entry coordinator pc op).length = width op := by
  cases op with
  | core op => cases op <;> simp [width,schedulerChildOp,contextAccessBlock,compileChildOp]
  | _ => simp [width,schedulerChildOp,compileChildOp,childPauseCode,virtualReadCode]

theorem blocks_length (entry : ℕ → ℕ) (coord pc : ℕ) (ops : OnlineProgram) :
    (blocks entry coord pc ops).length = (ops.map width).sum := by
  induction ops generalizing pc with
  | nil => simp [blocks]
  | cons op rest ih =>
    simpa [blocks,List.mapIdx_cons,op_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using congrArg (width op + ·) (ih (pc+1))

theorem schedulerChildEntry_next (start : ℕ) (child : OnlineProgram) {pc coord : ℕ}
    {op : OnlineInstruction} (fetch : child[pc]? = some op) :
    let entry := schedulerChildEntry start child
    entry (pc+1) = entry pc + (schedulerChildOp entry coord pc op).length := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp fetch
  simp [schedulerChildEntry,List.take_succ_eq_append_getElem lt,eq,op_length,Nat.add_assoc]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem ChildArray.ofFn_eq {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values) :
    List.ofFn (fun i : Fin len => mem (base+i.val)) = values := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using a.length_eq
  · intro i _ hi
    simpa only [List.getElem_ofFn] using a.cells i hi

theorem ChildInputArrays.preserve {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg) (f : ChildRunFrame s t) :
    ChildInputArrays t n m η G msg := by
  have base (j : ℕ) (h : 17 ≤ j ∧ j ≤ 24) := f.control j (by omega)
  have bound := f.control 56 (by simp)
  have keep {α : Type} {old new : ℕ → α} {j : ℕ} {xs : List α}
      (hj : 17 ≤ j ∧ j ≤ 20) (cells : ∀ i < s.nr 56, new i = old i)
      (ok : ChildArray old (s.nr j) (s.nr (j+4)) xs) :
      ChildArray new (t.nr j) (t.nr (j+4)) xs := by
    rw [base j (by omega),base (j+4) (by omega)]
    refine ⟨ok.length_eq,fun i hi => ?_⟩
    rw [cells _ (by have := a.reserved j hj.1 hj.2; rw [ok.length_eq] at this; omega)]
    exact ok.cells i hi
  refine ⟨keep (j := 17) (by decide) f.natCell a.initN,keep (j := 18) (by decide) f.realCell a.initR,
    keep (j := 19) (by decide) f.natCell a.updateN,keep (j := 20) (by decide) f.realCell a.updateR,?_⟩
  intro j lo hi
  rw [base j (by omega),base (j+4) (by omega),bound]
  exact a.reserved j lo hi

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open Filter

open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

variable {Slot State : Type*} [DecidableEq Slot]

theorem routedReadRun_visible {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (old new : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) (k : ℕ) :
    (∀ j i, i < ((routedReadStep draw select advance old)^[k] s).2 j → old j i = new j i) →
    (routedReadStep draw select advance new)^[k] s = (routedReadStep draw select advance old)^[k] s := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let u := (routedReadStep draw select advance old)^[k] s
    simp only [Function.iterate_succ_apply']
    change (∀ j i, i < (routedReadStep draw select advance old u).2 j → _) → _
    intro recorded
    by_cases hit : u.1 ∈ draw
    · have count (j : Slot) : u.2 j ≤ (routedReadStep draw select advance old u).2 j := by
        by_cases same : j = select u.1 <;>
          simp [routedReadStep,hit,routedTapeStep,Function.update_apply,same]
      have forward := ih (fun j i hi => recorded j i (hi.trans_le (count j)))
      rw [forward]
      change routedReadStep draw select advance new u = routedReadStep draw select advance old u
      have drawAgrees : new (select u.1) (u.2 (select u.1)) =
          old (select u.1) (u.2 (select u.1)) := by
        apply Eq.symm
        apply recorded
        simp [routedReadStep,hit,routedTapeStep]
      simp [routedReadStep,hit,routedTapeStep,drawAgrees]
    · have forward := ih (fun j i hi => recorded j i (by simpa [routedReadStep,hit] using hi))
      rw [forward]
      change routedReadStep draw select advance new u = routedReadStep draw select advance old u
      simp [routedReadStep,hit]

theorem schedulerDrawCount_mono (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    Monotone (fun ticks =>
      ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  rcases onlineStep_draws P n m b T ε G dec S ω
    ((onlineStep P n m b T ε G dec S ω)^[k] s) with stays|grows
  · rw [stays]
  · rw [grows,List.length_append]
    omega

/-- A block whose endpoints record the same number of draws contains
only deterministic transitions. In particular its scratch work does
not select any tape at intermediate instruction addresses. -/
theorem noDraw_of_equal_count (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length = s.history.2.2.length) :
    ∀ i < ticks, (onlineStep P n m b T ε G dec S ω)^[i] s ∉ schedulerDrawStates P := by
  let f := onlineStep P n m b T ε G dec S ω
  have mono := schedulerDrawCount_mono P n m b T ε G dec S ω s
  change (f^[ticks] s).history.2.2.length = s.history.2.2.length at same
  intro i hi draw
  let u := f^[i] s
  obtain ⟨running,live,r,fetch⟩ := draw
  change u.done = false at running
  change u.machine.halted = false at live
  change P[u.machine.pc]? = some (.uniform r) at fetch
  have increases : (f^[i+1] s).history.2.2.length = u.history.2.2.length+1 := by
    rw [Function.iterate_succ_apply']
    change (f u).history.2.2.length = _
    simp [f,onlineStep,running,live,fetch]
  have before : s.history.2.2.length ≤ u.history.2.2.length := mono (Nat.zero_le i)
  have after : (f^[i+1] s).history.2.2.length ≤ (f^[ticks] s).history.2.2.length := mono hi
  omega

/-- While a child is active, compare it with a parent tape whose tail is
that child's remaining stream. Only the cells consumed before suspension
need to agree with the real parent tape. -/
def schedulerSegmentTape (outer child : ℕ → ℝ) (start index : ℕ) (i : ℕ) : ℝ :=
  if i < start then outer i else child (index+(i-start))

theorem schedulerSegmentTape_tail (outer child : ℕ → ℝ) (start index i : ℕ) :
    schedulerSegmentTape outer child start index (start+i) = child (index+i) := by
  simp [schedulerSegmentTape]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Deliver the real message once the parent scheduler reaches this child
again. The recorded work and randomness remain exactly those at its yield. -/
noncomputable def resumeYield (n m b T : ℕ) (dec : Bool)
    (paused : InteractionState) (msg : EncodedUpdate) : InteractionState :=
  if T + 1 ≤ paused.outputs.length then paused else
    match deliver n m b dec paused.G msg with
    | none => paused
    | some G =>
      { paused with
        G := G
        message := msg
        done := false
        history := (paused.history.1 ++ msg.1, paused.history.2.1 ++ msg.2, paused.history.2.2) }

theorem deliver_empty_message (n m b : ℕ) (dec : Bool) (G : Graph) :
    deliver n m b dec G ([], []) = none := by simp [deliver]

/-- A live yield can be interrupted to run other scheduler work. Giving
the same eventual message has exactly the original child transition. -/
theorem onlineStep_eq_resume_pausedYield {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) :
    let paused := pausedYield P n m b T ε G dec ω s
    resumeYield n m b T dec paused (S paused.history) =
      onlineStep P n m b T ε G dec S ω s := by
  by_cases hFinal : T ≤ s.outputs.length
  · simp [pausedYield, onlineStep, hd, hh, hYield, resumeYield, hFinal]
  · simp [pausedYield, onlineStep, hd, hh, hYield, resumeYield,
      hFinal, deliver_empty_message, List.append_assoc]
    split <;> rename_i hDelivery <;> simp [hDelivery]

theorem pausedYield_visible_frame {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) :
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2 := by
  simp [pausedYield, onlineStep, hd, hh, hYield, deliver_empty_message]

theorem resumeYield_no_charge (n m b T : ℕ) (dec : Bool)
    (paused : InteractionState) (msg : EncodedUpdate) :
    let resumed := resumeYield n m b T dec paused msg
    resumed.work = paused.work ∧ resumed.outputs = paused.outputs ∧
      resumed.history.2.2 = paused.history.2.2 ∧ resumed.machine = paused.machine := by
  unfold resumeYield
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem resumeYield_accepts {n m b T : ℕ} {dec : Bool}
    {paused : InteractionState} {msg : EncodedUpdate} {next : Graph}
    (hHorizon : paused.outputs.length ≤ T) (hDeliver : deliver n m b dec paused.G msg = some next) :
    let resumed := resumeYield n m b T dec paused msg
    resumed.G = next ∧ resumed.done = false ∧ resumed.message = msg ∧
      resumed.outputs = paused.outputs ∧ resumed.machine = paused.machine := by
  have h : ¬T + 1 ≤ paused.outputs.length := by omega
  simp [resumeYield, h, hDeliver]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

theorem popActivationTape_update {k : ℕ} (j : Fin (k+1)) (tapes : Fin (k+1) → BucketTape) :
    popActivationTape j tapes = (tapes j 0,Function.update tapes j (shiftBucketTape (tapes j))) := by
  unfold popActivationTape
  change (tapes j 0,_) = (tapes j 0,_)
  congr 1
  apply (separateActivationTape j).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change shiftBucketTape (tapes j) = Function.update tapes j (shiftBucketTape (tapes j)) j
    simp
  · funext i
    change tapes (j.succAbove i) = Function.update tapes j (shiftBucketTape (tapes j)) (j.succAbove i)
    rw [Function.update_of_ne (j.succAbove_ne i)]

/-- During one activation all draws come from its own stream. The
routed machine agrees with the single-stream execution throughout it. -/
theorem optionalScheduler_single_slot {State : Type*} {k : ℕ}
    (draw : Set State) (advance : State → ℝ → State) (select : State → Fin (k+1))
    (state : State) (tapes : Fin (k+1) → BucketTape) (j : Fin (k+1)) (ticks : ℕ) :
    let single := optionalSchedulerDraw draw advance
      (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    (∀ i < ticks, let s := ((single^[i]) (state,tapes j)).1
      s ∈ draw → select s = j) →
    (routed^[ticks]) (state,tapes) =
      (((single^[ticks]) (state,tapes j)).1,Function.update tapes j ((single^[ticks]) (state,tapes j)).2) := by
  classical
  let single := optionalSchedulerDraw draw advance
    (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  dsimp only
  induction ticks with
  | zero =>
    intro _
    change (state,tapes) = (state,Function.update tapes j (tapes j))
    simp
  | succ t ih =>
    intro inside
    let p := (single^[t]) (state,tapes j)
    have agree := ih (fun i hi => inside i (by omega))
    change (routed^[t]) (state,tapes) = (p.1,Function.update tapes j p.2) at agree
    change (routed^[t+1]) (state,tapes) = _
    change _ = (((single^[t+1]) (state,tapes j)).1,Function.update tapes j ((single^[t+1]) (state,tapes j)).2)
    rw [Function.iterate_succ_apply' routed,Function.iterate_succ_apply' single,agree]
    change routed (p.1,Function.update tapes j p.2) =
      ((single p).1,Function.update tapes j (single p).2)
    by_cases draws : p.1 ∈ draw
    · have here : select p.1 = j := inside t (by omega) draws
      simp [routed,single,optionalSchedulerDraw,draws,here,popActivationTape_update,Function.update_idem]
    · simp [routed,single,optionalSchedulerDraw,draws]

/-- The single-tape schedule reads exactly the tape cells consumed by
the actual RAM, including across deterministic coordinator instructions. -/
theorem schedulerSequential_from (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (start : InteractionState) (ticks : ℕ) :
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := (onlineStep P n m b T ε G dec S ω)^[ticks] start
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      (start,fun i => ω (start.history.2.2.length+i)) = (s,fun i => ω (s.history.2.2.length+i)) := by
  classical
  dsimp only
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let s := (onlineStep P n m b T ε G dec S ω)^[k] start
    let t := onlineStep P n m b T ε G dec S ω s
    rw [Function.iterate_succ_apply',ih]
    rw [show (onlineStep P n m b T ε G dec S ω)^[k+1] start = t by
      simp only [t,s,Function.iterate_succ_apply']]
    change optionalSchedulerDraw (schedulerDrawStates P)
      (fun u x => onlineStep P n m b T ε G dec S (fun _ => x) u)
      (fun _ (tape : BucketTape) => (tape 0,fun i => tape (i+1)))
      (s,fun i => ω (s.history.2.2.length+i)) = (t,fun i => ω (t.history.2.2.length+i))
    by_cases hd : s.done = true
    · simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hd]
    by_cases hl : s.machine.halted = true
    · simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hl]
    have d : s.done = false := Bool.eq_false_iff.mpr hd
    have live : s.machine.halted = false := Bool.eq_false_iff.mpr hl
    cases fetch : P[s.machine.pc]? with
    | none => simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hd,hl,fetch]
    | some op =>
      cases op <;> simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,
        hd,hl,d,live,fetch,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;>
        split <;> (try split) <;> simp

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

def unreadActivationTapes {k : ℕ} (tapes : Fin (k+1) → BucketTape) (seen : Fin (k+1) → ℕ) :
    Fin (k+1) → BucketTape := fun j i => tapes j (seen j+i)

/-- The counter model used for transcript replay is the same execution
as the unread-stream model used for the probability bound. -/
theorem routedReadRun_tape_view {State : Type*} {k : ℕ} (draw : Set State)
    (advance : State → ℝ → State) (select : State → Fin (k+1)) (tapes : Fin (k+1) → BucketTape)
    (state : State) (seen : Fin (k+1) → ℕ) (ticks : ℕ) :
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let q := (routedReadStep draw select advance tapes)^[ticks] (state,seen)
    (routed^[ticks]) (state,unreadActivationTapes tapes seen) =
      (q.1,unreadActivationTapes tapes q.2) := by
  classical
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  let fromCounters (p : State × (Fin (k+1) → ℕ)) := (p.1,unreadActivationTapes tapes p.2)
  let counter := routedReadStep draw select advance tapes
  have step (p : State × (Fin (k+1) → ℕ)) : routed (fromCounters p) = fromCounters (counter p) := by
    by_cases active : p.1 ∈ draw
    · simp [routed,fromCounters,counter,routedReadStep,optionalSchedulerDraw,active,popActivationTape_update,
        routedTapeStep,unreadActivationTapes,shiftBucketTape]
      funext j i
      by_cases same : j = select p.1 <;>
        simp [unreadActivationTapes,shiftBucketTape,Function.update_apply,same,
          Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    · simp [routed,fromCounters,counter,routedReadStep,optionalSchedulerDraw,active]
  change (routed^[ticks]) (fromCounters (state,seen)) = fromCounters ((counter^[ticks]) (state,seen))
  induction ticks with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply' routed,Function.iterate_succ_apply' counter,ih,step]

theorem schedulerRouted_from_single (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => ω (s.history.2.2.length+i))
    (only : ∀ i < ticks,
      let u := (onlineStep P n m b T ε G dec S ω)^[i] s
      u ∈ schedulerDrawStates P → u.machine.nr 1 = s.machine.nr 1) :
    let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := (onlineStep P n m b T ε G dec S ω)^[ticks] s
    (routed^[ticks]) (s,tapes) =
      (t,Function.update tapes (schedulerActiveSlot slots s) (fun i => ω (t.history.2.2.length+i))) := by
  let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
  let j := schedulerActiveSlot slots s
  let single := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun (_ : InteractionState) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
  have perStep (i : ℕ) :
      (single^[i]) (s,tapes j) =
        ((onlineStep P n m b T ε G dec S ω)^[i] s,
          fun r => ω (((onlineStep P n m b T ε G dec S ω)^[i] s).history.2.2.length+r)) := by
    rw [stream]
    exact schedulerSequential_from P n m b T ε G dec S ω s i
  have fixed (i : ℕ) (hi : i < ticks) :
      let p := ((single^[i]) (s,tapes j)).1
      p ∈ schedulerDrawStates P → schedulerActiveSlot slots p = j := by
    rw [perStep i]
    dsimp only
    intro draws
    change _ = schedulerActiveSlot slots s
    simp [schedulerActiveSlot,only i hi draws]
  have main := optionalScheduler_single_slot (schedulerDrawStates P) advance (schedulerActiveSlot slots)
    s tapes j ticks fixed
  change _ = (((single^[ticks]) (s,tapes j)).1,Function.update tapes j ((single^[ticks]) (s,tapes j)).2) at main
  rw [perStep ticks] at main
  exact main

theorem schedulerEncodedMessage_of_arrays {s : InteractionState} {n m : ℕ} {η : ℝ}
    {G : Graph} {msg : EncodedUpdate} (arrays : ChildInputArrays s.machine n m η G msg)
    (shape : msg.1.length = 2 ∧ msg.2 = [] ∨ msg.1.length = 4 ∧ msg.2.length = 1) :
    schedulerEncodedMessage s = msg := by
  have natLength := arrays.updateN.length_eq
  have realLength := arrays.updateR.length_eq
  have payload := arrays.updateN.ofFn_eq
  rcases shape with ⟨len,real⟩|⟨len,real⟩
  · rw [len] at natLength
    have data : List.ofFn (fun i : Fin 2 => s.machine.nm (s.machine.nr 19+i.val)) = msg.1 := by
      rw [← natLength]
      exact payload
    unfold schedulerEncodedMessage
    rw [if_pos natLength, data,← real]
  · rw [len] at natLength
    have data : List.ofFn (fun i : Fin 4 => s.machine.nm (s.machine.nr 19+i.val)) = msg.1 := by
      rw [← natLength]
      exact payload
    have values : [s.machine.rm (s.machine.nr 20)] = msg.2 := by
      cases h : msg.2 with
      | nil => simp [h] at real
      | cons w tail =>
        have empty : tail = [] := by simpa [h] using real
        subst tail
        have fetched := arrays.updateR.cells 0 (by simp [h])
        simpa [h] using fetched
    unfold schedulerEncodedMessage
    rw [if_neg (by omega : s.machine.nr 23 ≠ 2),if_pos natLength,data,values]

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

def childBody (start callback : ℕ) (P : OnlineProgram) : OnlineProgram :=
  blocks (schedulerChildEntry start P) callback 0 P ++ [.core .halt]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def SchedulerTargetsAtLeast (base : ℕ) : OnlineInstruction → Prop
  | .core (.natBranch _ _ a b) | .core (.realBranch _ _ a b) => base ≤ a ∧ base ≤ b
  | .core (.jump a) => base ≤ a
  | _ => True

theorem childTargets (base start callback pc : ℕ) (P : OnlineProgram)
    (placed : base ≤ start) (after : base ≤ callback) :
    ∀ op, ∀ ins ∈ schedulerChildOp (schedulerChildEntry start P) callback pc op,
      SchedulerTargetsAtLeast base ins := by
  have loc (j : ℕ) : base ≤ schedulerChildEntry start P j := by
    unfold schedulerChildEntry
    omega
  have access (bank store : Bool) (a v : ℕ) :
      ∀ ins ∈ contextAccessBlock (schedulerChildEntry start P pc) bank store a v,
        SchedulerTargetsAtLeast base ins := by
    intro ins h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨core,_,rfl⟩ := List.mem_map.mp h
      cases core <;> simp [relocateBranch,SchedulerTargetsAtLeast] <;> have := loc pc <;> omega
    · cases store
      · simp at h
      · obtain ⟨core,member,rfl⟩ := List.mem_map.mp h
        simp [appendStoreLogCode] at member
        rcases member with rfl|rfl|rfl|rfl|rfl <;> trivial
  have input (bank : Bool) (reg len dst addr : ℕ) :
      ∀ ins ∈ (virtualReadCode bank (schedulerChildEntry start P pc) reg len dst addr).map .core,
        SchedulerTargetsAtLeast base ins := by
    intro ins h
    obtain ⟨op,member,rfl⟩ := List.mem_map.mp h
    cases bank <;> simp [virtualReadCode] at member <;>
      rcases member with rfl|rfl|rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast] <;>
      have := loc pc <;> omega
  intro op ins h
  cases op with
  | core c =>
    cases c <;> simp only [schedulerChildOp,compileChildOp] at h
    all_goals first | exact access _ _ _ _ ins h |
      (have eq := List.mem_singleton.mp h; subst ins; simp [SchedulerTargetsAtLeast,loc])
  | inputNat dst addr => exact input false 17 21 dst addr ins h
  | inputReal dst addr => exact input true 18 22 dst addr ins h
  | updateNat dst addr => exact input false 19 23 dst addr ins h
  | updateReal dst addr => exact input true 20 24 dst addr ins h
  | uniform dst =>
    simp [schedulerChildOp,compileChildOp] at h
    subst ins
    trivial
  | yield =>
    simp only [schedulerChildOp,childPauseCode,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · trivial
    · exact after

theorem childBodyTargets (base start callback : ℕ) (P : OnlineProgram)
    (placed : base ≤ start) (after : base ≤ callback) :
    ∀ ins ∈ childBody start callback P, SchedulerTargetsAtLeast base ins := by
  intro ins h
  simp only [childBody,List.mem_append,List.mem_singleton] at h
  rcases h with h | rfl
  · unfold blocks at h
    obtain ⟨ops,hops,hin⟩ := List.mem_flatten.mp h
    obtain ⟨j,_,eq⟩ := List.mem_mapIdx.mp hops
    rw [← eq] at hin
    exact childTargets base start callback (0+j) P placed after _ _ hin
  · trivial

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def physicalChildCell (s : ArithmeticState) (i : ℕ) :=
  contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell i)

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

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem switchRegisters_strength_mem (decomposer child : OnlineProgram) :
    (true,2000) ∈ switchRegistersWithStrength decomposer child := by
  simp [switchRegistersWithStrength]

theorem switchRegisters_le_withStrength (decomposer child : OnlineProgram) (r : Bool × ℕ)
    (mem : r ∈ switchRegisters decomposer child) : r ∈ switchRegistersWithStrength decomposer child := by
  simp [switchRegistersWithStrength,mem]

theorem coreSupport {regs : List (Bool × ℕ)} (ops : List ArithmeticInstruction)
    (q : ArithmeticState) (op : ArithmeticInstruction) (live : q.halted = false)
    (fetch : ops[q.pc]? = some op) (h : RegistersSupported regs q)
    (tracked : ∀ r, writtenRegister op = some r → r ∈ regs) :
    RegistersSupported regs (arithmeticStep ops q) := by
  constructor
  all_goals
    intro i absent
    cases op <;> simp_all [arithmeticStep,writtenRegister,Function.update_apply,h.natural,h.real] <;>
      rintro rfl <;> contradiction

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

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem childDeletionCode_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (separate : s.nr 17 + s.nr 21 ≤ s.nr 19) (room : s.nr 19+2 ≤ s.nr 56) :
    let t := (arithmeticStep childDeletionCode)^[6] s
    ChildInputArrays t n m η G ([1,s.nr 15],[]) ∧ t.pc = 6 ∧ t.halted = false ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i, i < s.nr 19 ∨ s.nr 19+2 ≤ i → t.nm i = s.nm i) ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.nr j = s.nr j) := by
  let t := (arithmeticStep childDeletionCode)^[6] s
  have mem : t.nm = Function.update (Function.update s.nm (s.nr 19) 1) (s.nr 19+1) (s.nr 15) := by
    simp [t,childDeletionCode,Function.iterate_succ_apply',arithmeticStep,hp,hl]
  have ctl (j : ℕ) (h₁ : j ≠ 8) (h₂ : j ≠ 9) (h₃ : j ≠ 23) (h₄ : j ≠ 24) : t.nr j = s.nr j := by
    simp [t,childDeletionCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,h₁,h₂,h₃,h₄]
  have intact (i : ℕ) (hi : i < s.nr 19 ∨ s.nr 19+2 ≤ i) : t.nm i = s.nm i := by
    rw [mem]; simp (disch := omega) only [Function.update_of_ne]
  have facts : t.pc = 6 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 23 = 2 ∧ t.nr 24 = 0 := by
    simp [t,childDeletionCode,Function.iterate_succ_apply',arithmeticStep,hp,hl]
  obtain ⟨pos,live,rm,rr,ln,lr⟩ := facts
  change ChildInputArrays t n m η G ([1,s.nr 15],[]) ∧ _
  refine ⟨⟨?_,?_,?_,?_,?_⟩,pos,live,rm,rr,intact,ctl⟩
  · rw [ctl 17 (by decide) (by decide) (by decide) (by decide),ctl 21 (by decide) (by decide) (by decide) (by decide)]
    refine ⟨a.initN.length_eq,fun i hi => (intact _ (Or.inl ?_)).trans (a.initN.cells i hi)⟩
    have len := a.initN.length_eq
    omega
  · simpa only [rm,ctl 18 (by decide) (by decide) (by decide) (by decide),
      ctl 22 (by decide) (by decide) (by decide) (by decide)] using a.initR
  · refine ⟨ln,?_⟩
    intro i hi
    change i < 2 at hi
    rw [ctl 19 (by decide) (by decide) (by decide) (by decide),mem]
    interval_cases i <;> simp
  · exact ⟨lr,by intro i hi; simp at hi⟩
  · intro j hj hk
    interval_cases j <;> simp (disch := decide) only [ctl,ln,lr,Nat.reduceAdd,Nat.add_zero]
    all_goals first | exact room | exact a.reserved _ (by decide) (by decide) |
      exact (Nat.le_add_right _ _).trans (a.reserved 20 (by decide) (by decide))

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

/-- Only real register operands interfere with the injected coefficient. -/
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

set_option maxRecDepth 8192 in
/-- The first use sets the initial sampling rate. The second reconstructs
the maximum degree from the inverse sampling rate. -/
theorem sampledStrength_locations (K : ℕ) :
    (sampledRefreshProgram K)[126]? = some (.core (.realConst 61 ((10000*K : ℕ) : ℚ))) ∧
    (sampledRefreshProgram K)[316]? = some (.core (.realConst 144 ((10000*K : ℕ) : ℚ))) := by
  constructor <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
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

set_option maxRecDepth 8192 in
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

def smallDivisor (three : Bool) : ℕ := if three then 3 else 2

/-- If the current prefix is the quotient at the preceding scale, the
comparison in the RAM determines its next low bit. -/
theorem quotientPrefixStep (d x k : ℕ) (hd : 0 < d) :
    let prefix' := x/(d*2^(k+1))
    let trial := 2*prefix'+1
    (if d*trial*2^k ≤ x then trial else 2*prefix') = x/(d*2^k) := by
  let base := d*2^k
  have pos : 0 < base := by dsimp [base]; positivity
  have scale : d*2^(k+1) = base*2 := by simp [base,pow_succ,Nat.mul_assoc]
  rw [scale,← Nat.div_div_eq_div_mul]
  let q := x/base
  have qr := Nat.mod_add_div q 2
  have rem := Nat.mod_lt q (by decide : 0 < 2)
  have cmp : d*(2*(q/2)+1)*2^k ≤ x ↔ 2*(q/2)+1 ≤ q := by
    change _ ↔ 2*(q/2)+1 ≤ x/base
    rw [Nat.le_div_iff_mul_le pos]
    have eq : d*(2*(q/2)+1)*2^k = (2*(q/2)+1)*base := by dsimp [base]; ring
    rw [eq]
  change (if d*(2*(q/2)+1)*2^k ≤ x then 2*(q/2)+1 else 2*(q/2)) = q
  by_cases accept : d*(2*(q/2)+1)*2^k ≤ x
  · rw [if_pos accept]
    have h := cmp.mp accept
    omega
  · rw [if_neg accept]
    have h : ¬ 2*(q/2)+1 ≤ q := fun h => accept (cmp.mpr h)
    omega

theorem schedulerQuotientScale (three : Bool) (s : ArithmeticState) (k : ℕ)
    (hp : s.pc = 7) (hl : s.halted = false) (left : s.nr 12 = k)
    (zero : s.nr 8 = 0) (one : s.nr 9 = 1) :
    let t := (arithmeticStep (schedulerQuotientCode three))^[4*k+1] s
    t = {s with
      pc := 11
      nr := Function.update (Function.update s.nr 11 (s.nr 11*2^k)) 12 0} := by
  let f := arithmeticStep (schedulerQuotientCode three)
  induction k generalizing s with
  | zero =>
    change f^[1] s = _
    have h12 : Function.update s.nr 12 0 = s.nr := by
      funext j
      by_cases h : j = 12 <;> simp [Function.update_apply,h,left]
    simp [f,schedulerQuotientCode,arithmeticStep,hp,hl,left,zero,h12]
  | succ k ih =>
    let u : ArithmeticState := {s with
      pc := 7
      nr := Function.update (Function.update s.nr 11 (s.nr 11+s.nr 11)) 12 k}
    have steps : f^[4] s = u := by
      simp [f,u,schedulerQuotientCode,arithmeticStep,Function.iterate_succ_apply',hp,hl,left,zero,one]
    have later := ih u rfl hl (by simp [u]) (by simpa [u] using zero) (by simpa [u] using one)
    change f^[4*(k+1)+1] s = _
    rw [show 4*(k+1)+1 = (4*k+1)+4 by omega,Function.iterate_add_apply,steps]
    change f^[4*k+1] u = _ at later
    rw [later]
    simp [u,pow_succ]
    funext i
    by_cases a : i = 11 <;> by_cases b : i = 12 <;> simp [a,b] <;> ring

theorem schedulerQuotient_correct (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (left : s.nr 32 = bits) (hz : s.nr 8 = 0)
    (ho : s.nr 9 = 1) (initial : s.nr 33 = s.nr 31/(smallDivisor three * 2^bits)) :
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (schedulerQuotientCode three))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = s.nr 31/smallDivisor three ∧
        t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
        (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j) := by
  let f := arithmeticStep (schedulerQuotientCode three)
  induction bits generalizing s with
  | zero =>
    refine ⟨1,by omega,?_⟩
    simp [f,schedulerQuotientCode,Function.iterate_one,arithmeticStep,hp,hl,left,hz] at initial ⊢
    exact initial
  | succ k ih =>
    let d := smallDivisor three
    let low := 2*s.nr 33
    let trial := low+1
    let u : ArithmeticState := {s with
      pc := 7
      nr := Function.update (Function.update (Function.update (Function.update (Function.update
        s.nr 32 k) 33 low) 10 trial) 11 (d*trial)) 12 k}
    have beforeScale : f^[7] s = u := by
      cases three
      all_goals
        simp [f,u,d,low,trial,smallDivisor,schedulerQuotientCode,arithmeticStep,
          Function.iterate_succ_apply',hp,hl,left,hz,ho]
        funext j
        by_cases a : j = 11 <;> simp [Function.update_apply,a,Nat.two_mul] <;> omega
    let v : ArithmeticState := {u with
      pc := 11
      nr := Function.update (Function.update u.nr 11 (d*trial*2^k)) 12 0}
    have scaled : f^[4*k+1] u = v := by
      have reach := schedulerQuotientScale three u k rfl hl (by simp [u])
        (by simpa [u] using hz) (by simpa [u] using ho)
      change f^[4*k+1] u = _ at reach
      rw [reach]
      simp [v,u]
    let accept := d*trial*2^k ≤ s.nr 31
    let nextCost := if accept then 3 else 2
    let w : ArithmeticState := {v with
      pc := 0
      nr := if accept then Function.update v.nr 33 trial else v.nr}
    have choose : f^[nextCost] v = w := by
      by_cases h : accept <;>
        simp [f,accept,nextCost,w,v,u,schedulerQuotientCode,arithmeticStep,Function.iterate_succ_apply',hl,h,hz]
    have unchanged (j : ℕ) (a : j ≠ 10) (b : j ≠ 11) (c : j ≠ 12) (e : j ≠ 32) (g : j ≠ 33) :
        w.nr j = s.nr j := by
      by_cases mark : accept <;> simp [mark,w,v,u,a,b,c,e,g]
    have budget : w.nr 32 = k := by by_cases mark : accept <;> simp [mark,w,v,u]
    have num := unchanged 31 (by decide) (by decide) (by decide) (by decide) (by decide)
    have next : w.nr 33 = w.nr 31/(d*2^k) := by
      rw [num]
      have step := quotientPrefixStep d (s.nr 31) k (by cases three <;> decide)
      change s.nr 33 = s.nr 31/(d*2^(k+1)) at initial
      rw [← initial] at step
      by_cases mark : accept <;> simpa [w,v,u,mark,accept,trial,low] using step
    obtain ⟨ticks,cost,res⟩ := ih w rfl hl budget
      ((unchanged 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz)
      ((unchanged 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ho) next
    have within : nextCost ≤ 3 := by dsimp [nextCost]; split <;> decide
    refine ⟨ticks+(nextCost+(4*k+1+7)),?_,?_⟩
    · have lower : k*(11+4*k) ≤ k*(11+4*(k+1)) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.succ_mul k (11+4*(k+1))]
      omega
    · rw [Function.iterate_add_apply f ticks (nextCost+(4*k+1+7)),
        Function.iterate_add_apply f nextCost (4*k+1+7),
        Function.iterate_add_apply f (4*k+1) 7,beforeScale,scaled,choose]
      obtain ⟨pc,live,quot,nat,real,regs,safe⟩ := res
      exact ⟨pc,live,quot.trans (congrArg (· / d) num),nat,real,regs,
        fun j a b c e g => (safe j a b c e g).trans (unchanged j a b c e g)⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem coreAt_targets {lower base : ℕ} (places : lower ≤ base)
    (code : List ArithmeticInstruction) :
    ∀ op ∈ coreAt base code, SchedulerTargetsAtLeast lower op := by
  intro op h
  obtain ⟨ins,_,rfl⟩ := List.mem_map.mp h
  cases ins <;> simp [SchedulerTargetsAtLeast,relocateBranch] <;> omega

theorem restoreRegisters_targets (lower base : ℕ) (regs : List (Bool × ℕ)) (fits : lower ≤ base) :
    ∀ op ∈ (restoreChildRegistersCode base regs).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  induction regs generalizing base with
  | nil => simp [restoreChildRegistersCode]
  | cons r rs ih =>
    obtain ⟨bank,index⟩ := r
    intro op h
    simp only [restoreChildRegistersCode,List.map_append,List.mem_append] at h
    rcases h with localBlock|later
    · apply coreAt_targets fits _ op
      simpa only [coreAt,List.map_map,Function.comp_def] using localBlock
    · exact ih (base+14) (by omega) op later

theorem schedulerBootCode_length (base K entry : ℕ) : (schedulerBootCode base K entry).length = 80 := by
  simp [schedulerBootCode,samplingStrengthCode,coreAt,storeLogArenaCode_length,decomposerInputSetup,
    decomposerDimensions,allocateChildInputCode,copyDecomposerNatCode,writeUnitWeights]

theorem schedulerResume_targets (lower base : ℕ) (targets : List ℕ) (placed : lower ≤ base)
    (inside : ∀ target ∈ targets, lower ≤ target) :
    ∀ op ∈ (resumeDispatchCode base targets).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  induction targets generalizing base with
  | nil =>
    intro op h
    simp [resumeDispatchCode] at h
    subst op
    trivial
  | cons target rest ih =>
    intro op h
    have head := inside target (by simp)
    have tail : ∀ t ∈ rest, lower ≤ t := fun t ht => inside t (List.mem_cons_of_mem _ ht)
    simp only [resumeDispatchCode,List.map_append,List.mem_append] at h
    rcases h with h|h
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast] <;> omega
    · exact ih (base+3) (by omega) tail op h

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

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- A compiled child occupies its logical end address plus one halt
sentinel. This is independent of the callback target. -/
theorem expanderCompiledChild_length (leading trailing child : OnlineProgram) (callback : ℕ) :
    (compiledSchedulerChild leading callback child trailing).length =
      schedulerChildEntry leading.length child child.length + 1 + trailing.length := by
  simp [compiledSchedulerChild, schedulerChildEntry, blocks_length, Nat.add_assoc]
  omega

/-- A privately compiled child has a suffix that does not depend on the
length of the code after it. -/
theorem expanderCompiledChild_nested (leading child middle next suffix : OnlineProgram)
    (callback finish stop start : ℕ) (hStart : leading.length = start) :
    ∃ front trailing, front.length = start ∧
      compiledSchedulerChild
        (compiledSchedulerChild (compiledSchedulerChild leading callback child []) finish middle [])
        stop next suffix =
          compiledSchedulerChild front callback child trailing := by
  let L := compiledSchedulerChild leading callback child []
  let M := compiledSchedulerChild L finish middle []
  let tail := blocks (schedulerChildEntry L.length middle) finish 0 middle ++
    [.core .halt] ++ blocks (schedulerChildEntry M.length next) stop 0 next ++ [.core .halt] ++ suffix
  refine ⟨leading, tail, hStart, ?_⟩
  simp only [tail, L, M, compiledSchedulerChild, List.append_nil, List.append_assoc]

/-- Recover the linker prefix needed by the existing child simulation. -/
theorem expanderCoordinator_sampledLayout (D q samplingK : ℕ) :
    let addresses := expanderCoordinatorAddresses D q samplingK
    ∃ leading trailing : OnlineProgram,
      leading.length = addresses.sampledChild ∧
      expanderCoordinatorProgram D q samplingK =
        compiledSchedulerChild leading addresses.sampledCallback
          (configurableAdditiveProgram 2000 2001) trailing := by
  dsimp only
  unfold expanderCoordinatorAddresses expanderCoordinatorProgram expanderCoordinatorAssembly
  dsimp only
  apply expanderCompiledChild_nested
  simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
    List.length_cons, List.length_nil, schedulerBootCode_length, Nat.add_assoc, Nat.zero_add, Nat.add_zero]

theorem expanderCompiledChild_outer (leading child next body : OnlineProgram)
    (callback stop start : ℕ) (hStart : leading.length = start) :
    ∃ front trailing, front.length = start ∧
      compiledSchedulerChild (compiledSchedulerChild leading callback child []) stop next body =
        compiledSchedulerChild front callback child trailing := by
  let M := compiledSchedulerChild leading callback child []
  let tail := blocks (schedulerChildEntry M.length next) stop 0 next ++ [.core .halt] ++ body
  refine ⟨leading, tail, hStart, ?_⟩
  simp only [tail, M, compiledSchedulerChild, List.append_nil, List.append_assoc]

theorem expanderCoordinator_exactLayout (D q samplingK : ℕ) :
    let addresses := expanderCoordinatorAddresses D q samplingK
    ∃ leading trailing : OnlineProgram,
      leading.length = addresses.exactChild ∧
      expanderCoordinatorProgram D q samplingK =
        compiledSchedulerChild leading addresses.replay exactStorageOnlineProgram trailing := by
  dsimp only
  unfold expanderCoordinatorAddresses expanderCoordinatorProgram expanderCoordinatorAssembly
  dsimp only
  apply expanderCompiledChild_outer
  rw [expanderCompiledChild_length]
  simp only [List.length_nil, Nat.add_zero]
  congr 2
  simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
    List.length_cons, List.length_nil, schedulerBootCode_length, Nat.add_assoc, Nat.zero_add, Nat.add_zero]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderChildWidth_pos (op : OnlineInstruction) : 0 < width op := by
  cases op with
  | core instr =>
      cases instr <;> simp [width, schedulerChildOp, compileChildOp, contextAccessBlock,
        childContextMemoryCode, appendStoreLogCode, contextMemoryCode, contextAddressCode, childDataAddressCode]
  | inputNat | inputReal | updateNat | updateReal | uniform | yield =>
      simp [width, schedulerChildOp, compileChildOp, childPauseCode, virtualReadCode]

/-- Every logical child instruction owns a nonempty compiled block, so
saved continuation addresses preserve the order of the child's PCs. -/
theorem expanderChildEntry_lt (base : ℕ) (P : OnlineProgram) (i j : ℕ)
    (hLt : i < j) (hRange : j ≤ P.length) :
    schedulerChildEntry base P i < schedulerChildEntry base P j := by
  induction j with
  | zero => omega
  | succ j ih =>
      have hThere : j < P.length := by omega
      have hFetch : P[j]? = some P[j] := List.getElem?_eq_getElem hThere
      have hNext := schedulerChildEntry_next base P (coord := 0) hFetch
      dsimp only at hNext
      have hPos : 0 < (schedulerChildOp (schedulerChildEntry base P) 0 j P[j]).length := by
        rw [op_length]
        exact expanderChildWidth_pos P[j]
      have hStrict : schedulerChildEntry base P j < schedulerChildEntry base P (j + 1) := by
        rw [hNext]
        omega
      by_cases same : i = j
      · simpa [same] using hStrict
      · exact (ih (by omega) (by omega)).trans hStrict

/-- One dispatch-table segment contains the continuations of one private
program in increasing order. -/
theorem expanderResumeTargets_sorted (base : ℕ) (P : OnlineProgram) :
    ((List.range P.length).map (schedulerChildEntry base P)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  have ordered : (List.range P.length).Pairwise (· < ·) := List.pairwise_lt_range
  apply ordered.imp_of_mem
  intro i j _ hJ hLt
  exact expanderChildEntry_lt base P i j hLt (List.mem_range.mp hJ).le

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def expanderCoordinatorCallbackCode (D q K : ℕ) : OnlineProgram :=
  let A := expanderCoordinatorAddresses D q K
  [.core (.natConst 8 (expanderCoordinatorClippedTarget D q K)),
    .core (.natBranch 54 8 A.replay (A.sampledCallback + 2))] ++
    expanderPhaseCallback A.replay A.dispatch

theorem expanderPublication_tail (front scan callback dispatch prepare replay tail : OnlineProgram)
    (restart publication resume : ℕ)
    (hLength : (compiledSchedulerChild front restart scan []).length +
      callback.length + dispatch.length + prepare.length + replay.length = publication) :
    ∃ pre, pre.length = publication ∧ compiledSchedulerChild front restart scan
      (callback ++ (dispatch ++ (prepare ++ (replay ++ (expanderPhasePublish publication resume ++ tail))))) =
      pre ++ (expanderPhasePublish publication resume ++ tail) := by
  let pre := compiledSchedulerChild front restart scan [] ++ callback ++ dispatch ++ prepare ++ replay
  refine ⟨pre, ?_, ?_⟩
  · simpa only [pre, List.length_append] using hLength
  · simp only [pre, compiledSchedulerChild, List.append_nil, List.append_assoc]

/-- The coordinator exposes exactly the public yield and deletion
forwarding block proved by the publication and resume lemmas. -/
theorem expanderCoordinator_publicationAndResume (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    (∃ pre tail, pre.length = A.publication ∧ expanderCoordinatorProgram D q K =
      pre ++ (expanderPhasePublish A.publication A.resume ++
        ((resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).map .core ++ tail))) ∧
    (∃ front rest : OnlineProgram, front.length = A.replay ∧
      expanderCoordinatorProgram D q K =
        front ++ expanderCoreAt A.replay expanderPrepareReplayCode ++
          expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode ++ (.yield :: rest)) ∧
    (∃ front rest : OnlineProgram, front.length = A.sampledCallback ∧
      expanderCoordinatorProgram D q K = front ++ expanderCoordinatorCallbackCode D q K ++ rest) ∧
    (∃ front : OnlineProgram, front.length = A.restart ∧ expanderCoordinatorProgram D q K =
      front ++ expanderRestartContinuation A.restart A.exactChild A.sampledChild
        (switchRegistersWithStrength (exactStorageOnlineProgram ++ expanderRestartScanChild)
          (configurableAdditiveProgram 2000 2001))) ∧
    (∃ front rest : OnlineProgram, front.length = A.dispatch ∧
      expanderCoordinatorProgram D q K =
        embedCoreBlock front expanderCoordinatorDispatchCode
          ([.core (.jump A.replay), .core (.jump A.restartScan), .core (.jump A.restartScan)] ++ rest)) := by
  let A := expanderCoordinatorAddresses D q K
  let sampled := configurableAdditiveProgram 2000 2001
  let exactChild := exactStorageOnlineProgram
  let scan := expanderRestartScanChild
  let initial := expanderInitialDispatch 10 10
  let load := expanderDenseBootstrap initial [] D q K A.initialization
  let seed := expanderLocalCapacity.map OnlineInstruction.core ++ expanderSeedPhaseCode.map .core ++
    [expanderSelectChild A.exactChild A.sampledChild]
  let sampledPrefix := load ++ seed
  let exactPrefix := compiledSchedulerChild sampledPrefix A.sampledCallback sampled []
  let scanPrefix := compiledSchedulerChild exactPrefix A.replay exactChild []
  let callback := expanderCoordinatorCallbackCode D q K
  let dispatch := expanderCoreAt A.dispatch expanderCoordinatorDispatchCode ++
    [.core (.jump A.replay), .core (.jump A.restartScan), .core (.jump A.restartScan)]
  let prepare := expanderCoreAt A.replay expanderPrepareReplayCode
  let replay := expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode
  let resume := (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).map OnlineInstruction.core
  let tail := expanderRestartContinuation A.restart A.exactChild A.sampledChild
    (switchRegistersWithStrength (exactChild ++ scan) sampled)
  have hProgram : expanderCoordinatorProgram D q K = compiledSchedulerChild scanPrefix A.restart scan
      (callback ++ (dispatch ++ (prepare ++ (replay ++ (expanderPhasePublish A.publication A.resume ++
        (resume ++ tail)))))) := by
    simp only [scanPrefix, exactPrefix, sampledPrefix, load, seed, callback, dispatch, prepare,
      replay, resume, tail, expanderCoordinatorCallbackCode, expanderCoordinatorClippedTarget,
      sampled, exactChild, scan, initial, A, expanderCoordinatorProgram,
      expanderCoordinatorTargets, expanderCoordinatorAddresses, expanderCoordinatorAssembly, List.append_assoc]
  have hLoad : load.length = A.initialization := by
    unfold load A expanderCoordinatorAddresses expanderCoordinatorAssembly
    simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
      List.length_nil, schedulerBootCode_length, Nat.add_zero, initial]
  have hSampled : sampledPrefix.length = A.sampledChild := by
    have size : A.sampledChild = A.initialization +
        (expanderLocalCapacity.length + expanderSeedPhaseCode.length + 1) := by
      unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
      rfl
    simp only [sampledPrefix, seed, List.length_append, List.length_map, List.length_cons,
      List.length_nil, hLoad, size]
  have hExact : exactPrefix.length = A.exactChild := by
    simp only [exactPrefix, expanderCompiledChild_length, hSampled, List.length_nil, Nat.add_zero]
    unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hScan : scanPrefix.length = A.restartScan := by
    simp only [scanPrefix, expanderCompiledChild_length, hExact, List.length_nil, Nat.add_zero]
    unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hCallback : (compiledSchedulerChild scanPrefix A.restart scan []).length = A.sampledCallback := by
    simp only [expanderCompiledChild_length, hScan, List.length_nil, Nat.add_zero]
    unfold A scan expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hLength : (compiledSchedulerChild scanPrefix A.restart scan []).length + callback.length +
      dispatch.length + prepare.length + replay.length = A.publication := by
    have hPublication : A.publication = A.sampledCallback + 4 + expanderCoordinatorDispatchCode.length + 3 +
        expanderPrepareReplayCode.length + expanderOutputLogCode.length := by
      unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
      rfl
    rw [hCallback, hPublication]
    simp only [callback, dispatch, prepare, replay, expanderCoordinatorCallbackCode, expanderCoreAt, expanderPhaseCallback, List.length_append,
      List.length_map, List.length_cons, List.length_nil]
    omega
  obtain ⟨pre, hPre, hTail⟩ := expanderPublication_tail scanPrefix scan callback dispatch prepare replay
    (resume ++ tail) A.restart A.publication A.resume hLength
  refine ⟨⟨pre, tail, hPre, hProgram.trans hTail⟩, ?_, ?_, ?_, ?_⟩
  · let front := compiledSchedulerChild scanPrefix A.restart scan [] ++ callback ++ dispatch
    refine ⟨front, (expanderPhasePublish A.publication A.resume).tail ++ (resume ++ tail), ?_, ?_⟩
    · have hReplay : A.replay = A.sampledCallback + 4 + expanderCoordinatorDispatchCode.length + 3 := by
        unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      rw [show front.length = _ from List.length_append, List.length_append, hCallback, hReplay]
      simp only [callback, dispatch, expanderCoordinatorCallbackCode, expanderCoreAt, expanderPhaseCallback,
        List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · rw [hProgram]
      simp only [front, prepare, replay, compiledSchedulerChild, List.append_nil, List.append_assoc]
      rfl
  · refine ⟨compiledSchedulerChild scanPrefix A.restart scan [],
      dispatch ++ (prepare ++ (replay ++ (expanderPhasePublish A.publication A.resume ++ (resume ++ tail)))),
      hCallback, ?_⟩
    rw [hProgram]
    simp only [callback, compiledSchedulerChild, List.append_nil, List.append_assoc]
  · let front := pre ++ expanderPhasePublish A.publication A.resume ++ resume
    refine ⟨front, ?_, ?_⟩
    · have hResume : A.resume = A.publication + (expanderPhasePublish A.publication A.resume).length := by
        have lengths : (expanderPhasePublish A.publication A.resume).length =
            (expanderPhasePublish 0 0).length := by simp [expanderPhasePublish]
        rw [lengths]
        unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      have hRestart : A.restart = A.resume + (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).length := by
        unfold A expanderCoordinatorTargets expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      change front.length = A.restart
      rw [show front.length = (pre ++ expanderPhasePublish A.publication A.resume).length + resume.length
          from List.length_append, List.length_append, hPre, ← hResume,
        show resume.length = (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).length
          from List.length_map _]
      exact hRestart.symm
    · simpa only [front, tail, sampled, exactChild, scan, List.append_assoc] using hProgram.trans hTail
  · let front := compiledSchedulerChild scanPrefix A.restart scan [] ++ callback
    have hFront : front.length = A.dispatch := by
      have hDispatch : A.dispatch = A.sampledCallback + 4 := by
        unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      rw [show front.length = _ from List.length_append, hCallback, hDispatch]
      rfl
    refine ⟨front, prepare ++ (replay ++ (expanderPhasePublish A.publication A.resume ++ (resume ++ tail))),
      hFront, ?_⟩
    rw [hProgram]
    unfold embedCoreBlock
    rw [hFront]
    simp only [front, dispatch, expanderCoreAt, compiledSchedulerChild, List.append_nil,
      List.append_assoc] <;> rfl

theorem expanderCoordinator_replayLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ front rest : OnlineProgram, front.length = A.replay ∧
      expanderCoordinatorProgram D q K =
        front ++ expanderCoreAt A.replay expanderPrepareReplayCode ++
          expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode ++
          (.yield :: rest) := by
  obtain ⟨front, rest, hLen, hCode⟩ := (expanderCoordinator_publicationAndResume D q K).2.1
  -- The common linker suffix begins with the coordinator's public yield.
  exact ⟨front, rest, hLen, hCode⟩

theorem expanderCoordinator_callbackLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ front rest : OnlineProgram, front.length = A.sampledCallback ∧
      expanderCoordinatorProgram D q K = front ++ expanderCoordinatorCallbackCode D q K ++ rest :=
  (expanderCoordinator_publicationAndResume D q K).2.2.1

theorem expanderCoordinator_dispatchLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ front rest : OnlineProgram, front.length = A.dispatch ∧
      expanderCoordinatorProgram D q K =
        embedCoreBlock front expanderCoordinatorDispatchCode
          ([.core (.jump A.replay), .core (.jump A.restartScan), .core (.jump A.restartScan)] ++ rest) :=
  (expanderCoordinator_publicationAndResume D q K).2.2.2.2

theorem expanderCoordinator_publicationLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ pre post, pre.length = A.publication ∧ expanderCoordinatorProgram D q K =
      pre ++ expanderPhasePublish A.publication A.resume ++ post := by
  obtain ⟨pre, tail, hLen, hLayout⟩ := (expanderCoordinator_publicationAndResume D q K).1
  exact ⟨pre, _, hLen, by simpa only [List.append_assoc] using hLayout⟩

theorem expanderCoordinator_resumeLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ pre post, pre.length = A.resume ∧ expanderCoordinatorProgram D q K =
      pre ++ (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).map .core ++ post := by
  let A := expanderCoordinatorAddresses D q K
  obtain ⟨front, post, hLen, hLayout⟩ := (expanderCoordinator_publicationAndResume D q K).1
  let pre := front ++ expanderPhasePublish A.publication A.resume
  have hOffset : A.resume = A.publication + (expanderPhasePublish 0 0).length := by
    unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hPhase : (expanderPhasePublish A.publication A.resume).length = (expanderPhasePublish 0 0).length := by
    simp [expanderPhasePublish]
  refine ⟨pre, post, ?_, ?_⟩
  · change pre.length = A.resume
    change front.length = A.publication at hLen
    rw [show pre.length = front.length + (expanderPhasePublish A.publication A.resume).length from
      List.length_append, hLen, hPhase, hOffset]
  · simpa only [pre, List.append_assoc] using hLayout

theorem expanderCoordinatorTargets_sorted (D q K : ℕ) :
    (expanderCoordinatorTargets D q K).Pairwise (· < ·) := by
  let A := expanderCoordinatorAddresses D q K
  let sampled := configurableAdditiveProgram 2000 2001
  let exactChild := exactStorageOnlineProgram
  have step : A.exactChild = schedulerChildEntry A.sampledChild sampled sampled.length + 1 := by
    unfold A sampled expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  change ((List.range sampled.length).map (schedulerChildEntry A.sampledChild sampled) ++
    (List.range exactChild.length).map (schedulerChildEntry A.exactChild exactChild)).Pairwise (· < ·)
  refine List.pairwise_append.mpr ⟨expanderResumeTargets_sorted _ _, expanderResumeTargets_sorted _ _, ?_⟩
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  have xBound := expanderChildEntry_lt A.sampledChild sampled i sampled.length (List.mem_range.mp hi) le_rfl
  have yBound : A.exactChild ≤ schedulerChildEntry A.exactChild exactChild j := by
    unfold schedulerChildEntry
    omega
  omega

def expanderYieldTag : OnlineInstruction → Bool
  | .yield => true
  | _ => false

theorem expanderYield_has_successor (P : OnlineProgram) (j : ℕ)
    (hLast : P.getLast? ≠ some .yield) (hYield : P[j]? = some .yield) : j + 1 < P.length := by
  have inside : j < P.length := (List.getElem?_eq_some_iff.mp hYield).1
  by_contra! last
  have atEnd : j = P.length - 1 := by omega
  exact hLast (by rw [List.getLast?_eq_getElem?, ← atEnd, hYield])

set_option maxRecDepth 8192 in
theorem expanderSampled_savedTarget (D q K pc : ℕ)
    (hYield : (configurableAdditiveProgram 2000 2001)[pc]? = some .yield) :
    schedulerChildEntry (expanderCoordinatorAddresses D q K).sampledChild
      (configurableAdditiveProgram 2000 2001) (pc + 1) ∈ expanderCoordinatorTargets D q K := by
  have inside := expanderYield_has_successor _ pc (by
    intro atEnd
    have tag := congrArg (Option.map expanderYieldTag) atEnd
    change some false = some true at tag
    contradiction) hYield
  unfold expanderCoordinatorTargets expanderResumeTargets
  exact List.mem_append_left _ (List.mem_map.mpr ⟨pc + 1, List.mem_range.mpr inside, rfl⟩)

theorem expanderExact_savedTarget (D q K pc : ℕ)
    (hYield : exactStorageOnlineProgram[pc]? = some .yield) :
    schedulerChildEntry (expanderCoordinatorAddresses D q K).exactChild
      exactStorageOnlineProgram (pc + 1) ∈ expanderCoordinatorTargets D q K := by
  have inside := expanderYield_has_successor _ pc (by
    intro atEnd
    have tag := congrArg (Option.map expanderYieldTag) atEnd
    change some false = some true at tag
    contradiction) hYield
  unfold expanderCoordinatorTargets expanderResumeTargets
  exact List.mem_append_right _ (List.mem_map.mpr ⟨pc + 1, List.mem_range.mpr inside, rfl⟩)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Assemble the coordinator's checked activation passages. A passage
may stop at a certifying prefix, or consume a valid deletion and return
to a ready checkpoint with a strictly smaller live graph. -/
theorem expanderPassages_reach_terminal {Tape : Type}
    (step : InteractionState × Tape → InteractionState × Tape)
    (ready : InteractionState × Tape → Prop) (terminal : Set InteractionState)
    (advance : ∀ p, ready p →
      (∃ ticks, ((step^[ticks]) p).1 ∈ terminal) ∨
      ∃ ticks, ready ((step^[ticks]) p) ∧ ((step^[ticks]) p).1.G.length < p.1.G.length)
    (p : InteractionState × Tape) (hReady : ready p) :
    ∃ ticks, ((step^[ticks]) p).1 ∈ terminal := by
  let size (p : InteractionState × Tape) := p.1.G.length
  have reach (n : ℕ) : ∀ p, size p = n → ready p → ∃ ticks, ((step^[ticks]) p).1 ∈ terminal := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro p hSize hp
        obtain hTerm | ⟨i, hNext, hLess⟩ := advance p hp
        · exact hTerm
        · let next := (step^[i]) p
          have smaller : size next < n := hSize ▸ hLess
          obtain ⟨j, hj⟩ := ih (size next) smaller next rfl hNext
          exact ⟨j+i, by rw [Function.iterate_add_apply]; exact hj⟩
  exact reach (size p) p rfl hReady

/-- A finished execution, or a prefix that just left the input promise,
is certified directly by its already published snapshots. -/
theorem expanderTerminal_of_frames (B : ResourceBounds) (n m : ℕ) (eps phi rho eta : ℝ)
    (s : InteractionState) (initial : Snapshot) (rest : List Snapshot)
    (hStop : s.done = true ∨ ¬ExpanderInputs n phi rho s.G)
    (hOut : s.outputs = initial :: rest) (hInit : (initial.work : ℝ) ≤ initBudget B n m eps)
    (hFrames : ∀ i o, s.outputs[i]? = some o →
      ExpanderInputs n phi rho o.G ∧ ExpanderPhaseFrame n phi rho eta o ∧
      ReweightedSubgraph n o.G o.H ∧ (o.H.length : ℝ) ≤ sizeBudget B n m eps ∧
      (o.work : ℝ) - initial.work ≤ updateBudget B m i eps) :
    s ∈ expanderTerminal B n m eps phi rho eta := by
  have first : observedFrame s 0 = (initial.G, initial.H, initial.work) := by
    simp [observedFrame, hOut]
  refine ⟨hStop, by simp [hOut], by simpa only [first] using hInit, ?_⟩
  intro i hi
  let o := s.outputs[i]
  have ho : s.outputs[i]? = some o := List.getElem?_eq_getElem hi
  have hObserved : observedFrame s i = (o.G, o.H, o.work) := by simp [observedFrame, ho]
  dsimp only
  rw [hObserved, first]
  exact hFrames i o ho

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Extend the certified output prefix by one checked publication.
If this yield ends the game or leaves the expander promise, the resulting
state already certifies success. Otherwise it delivers a valid deletion
inside the promise. -/
theorem expanderPublishFrame_step (P : OnlineProgram) (B : ResourceBounds) (n m T : ℕ)
    (eps phi rho eta : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape)
    (s : InteractionState) (firstWork : ℕ)
    (hOpen : s.done = false) (hLive : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) (hValid : ValidGraph n s.G)
    (hPrevious : ∀ j o, s.outputs[j]? = some o →
      expanderPublishedFrame B n m j firstWork eps phi rho eta o)
    (hCurrent : expanderPublishedFrame B n m s.outputs.length firstWork eps phi rho eta
      ⟨s.G, readOutput s.machine, s.work + 1⟩)
    (hFirst : s.outputs.head?.map Snapshot.work = some firstWork ∨
      s.outputs = [] ∧ firstWork = s.work + 1)
    (hInit : (firstWork : ℝ) ≤ initBudget B n m eps) :
    let t := onlineStep P n m 0 T eps G true S tape s
    (∀ j o, t.outputs[j]? = some o →
      expanderPublishedFrame B n m j firstWork eps phi rho eta o) ∧
    t.outputs.head?.map Snapshot.work = some firstWork ∧
    (t ∈ expanderTerminal B n m eps phi rho eta ∨
      ∃ id, t.done = false ∧ t.message = ([1, id], []) ∧
        deliver n m 0 true s.G ([1, id], []) = some t.G ∧
        ValidGraph n t.G ∧ t.G.length + 1 = s.G.length ∧ ExpanderInputs n phi rho t.G) := by
  let t := onlineStep P n m 0 T eps G true S tape s
  let snapshot : Snapshot := ⟨s.G, readOutput s.machine, s.work + 1⟩
  obtain ⟨hOut, _, _, _, hNext⟩ :=
    expanderPublicYield_step P n m T eps G S tape s hOpen hLive hYield hValid
  change t.outputs = s.outputs ++ [snapshot] at hOut
  have certified (j : ℕ) (o : Snapshot) (ho : t.outputs[j]? = some o) :
      expanderPublishedFrame B n m j firstWork eps phi rho eta o := by
    rw [hOut] at ho
    by_cases hEarlier : j < s.outputs.length
    · rw [List.getElem?_append_left hEarlier] at ho
      exact hPrevious j o ho
    · rw [List.getElem?_append_right (by omega : s.outputs.length ≤ j)] at ho
      have hAt : j = s.outputs.length := by
        by_contra hj
        have beyond : [snapshot].length ≤ j - s.outputs.length := by
          simp only [List.length_singleton]
          omega
        rw [List.getElem?_eq_none beyond] at ho
        contradiction
      subst j
      have hName : snapshot = o := by simpa using ho
      exact hName ▸ hCurrent
  obtain ⟨initial, rest, hList⟩ : ∃ initial rest, t.outputs = initial :: rest := by
    cases h : s.outputs with
    | nil => exact ⟨snapshot, [], by simp [hOut, h]⟩
    | cons a tail => exact ⟨a, tail ++ [snapshot], by simp [hOut, h]⟩
  have hHead : t.outputs.head?.map Snapshot.work = some firstWork := by
    rw [hOut]
    obtain hHad | ⟨hNil, hWork⟩ := hFirst
    · cases h : s.outputs with
      | nil => simp [h] at hHad
      | cons a tail => simpa [h] using hHad
    · simp [hNil, hWork, snapshot]
  have hInitial : initial.work = firstWork := by simpa [hList] using hHead
  have terminate (hStop : t.done = true ∨ ¬ ExpanderInputs n phi rho t.G) :
      t ∈ expanderTerminal B n m eps phi rho eta := by
    refine expanderTerminal_of_frames B n m eps phi rho eta t initial rest hStop hList
      (by rwa [hInitial]) ?_
    intro j o ho
    rw [hInitial]
    exact certified j o ho
  change (∀ j o, t.outputs[j]? = some o → _) ∧ t.outputs.head?.map Snapshot.work = some firstWork ∧ _
  refine ⟨certified, hHead, ?_⟩
  obtain hDone | ⟨id, hDone, hMsg, hDel, hNextValid, hLength⟩ := hNext
  · exact Or.inl (terminate (Or.inl hDone))
  by_cases hInput : ExpanderInputs n phi rho t.G
  · exact Or.inr ⟨id, hDone, hMsg, hDel, hNextValid, hLength, hInput⟩
  · exact Or.inl (terminate (Or.inr hInput))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The physical scheduler can change its low-memory buffers and its
control registers without changing the mounted child's resumed state. -/
theorem expanderActiveChildState_frame {s t : ArithmeticState} (pc : ℕ)
    (hSlot : t.nr 1 = s.nr 1) (hBits : t.nr 2 = s.nr 2) (hBase : t.nr 56 = s.nr 56)
    (hHalt : t.halted = s.halted)
    (hRegs : ∀ j ≥ 64, t.nr j = s.nr j ∧ t.rr j = s.rr j)
    (hMemory : ∀ i ≥ s.nr 56, t.nm i = s.nm i ∧ t.rm i = s.rm i) :
    activeChildState t pc = activeChildState s pc := by
  let u := activeChildState t pc
  let v := activeChildState s pc
  have hHigh (j : ℕ) : 64 ≤ childReg j := by simp [childReg]
  have hAddress (j : ℕ) :
      s.nr 56 ≤ contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + childDataCell j) := by
    have scale := Nat.le_mul_of_pos_right (s.nr 56 + childDataCell j)
      (show 0 < (2 : ℕ) ^ s.nr 2 by positivity)
    unfold contextAddress
    omega
  have hNR : u.nr = v.nr := funext fun j => (hRegs _ (hHigh j)).1
  have hRR : u.rr = v.rr := funext fun j => (hRegs _ (hHigh j)).2
  have hNM : u.nm = v.nm := by
    funext j
    simpa only [u, v, activeChildState, contextBankView, hSlot, hBits, hBase] using
      (hMemory _ (hAddress j)).1
  have hRM : u.rm = v.rm := by
    funext j
    simpa only [u, v, activeChildState, contextBankView, hSlot, hBits, hBase] using
      (hMemory _ (hAddress j)).2
  have hPC : u.pc = v.pc := rfl
  have hActive : u.halted = v.halted := hHalt
  change u = v
  cases hu : u
  cases hv : v
  simp only [hu, hv, ArithmeticState.mk.injEq] at hPC hNR hRR hNM hRM hActive ⊢
  exact ⟨hPC, hNR, hRR, hNM, hRM, hActive⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem arithmeticRegister_frame (program : List ArithmeticInstruction) (field : Bool)
    (reg : ℕ) (h : ∀ op ∈ program, writtenRegister op ≠ some (field,reg))
    (s : ArithmeticState) (ticks : ℕ) :
    let u := (arithmeticStep program)^[ticks] s
    if field then u.rr reg = s.rr reg else u.nr reg = s.nr reg := by
  have hStep (a : ArithmeticState) :
      if field then (arithmeticStep program a).rr reg = a.rr reg
      else (arithmeticStep program a).nr reg = a.nr reg := by
    by_cases hh : a.halted = true
    · cases field <;> simp [arithmeticStep,hh]
    have hh' : a.halted = false := Bool.eq_false_iff.mpr hh
    cases hp : program[a.pc]? with
    | none => cases field <;> simp [arithmeticStep,hh',hp]
    | some op =>
      have hOp := h op (List.mem_of_getElem? hp)
      cases field <;> cases op <;>
        simp [writtenRegister,arithmeticStep,hh',hp,Function.update_apply] at hOp ⊢ <;>
        intro he <;> exact (hOp he.symm).elim
  induction ticks with
  | zero => cases field <;> rfl
  | succ ticks ih =>
    have hNext := hStep ((arithmeticStep program)^[ticks] s)
    cases field <;>
      simp only [Bool.false_eq_true,if_false,if_true,Function.iterate_succ_apply'] at hNext ih ⊢ <;>
      exact hNext.trans ih

def onlineCoreCode (P : OnlineProgram) : List ArithmeticInstruction :=
  P.map fun op => match op with
    | .core instruction => instruction
    | _ => .halt

theorem onlineStep_core_fetch (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)) :
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1} := by
  simp [onlineStep, onlineCoreCode, hd, hh, hf]
  congr 1

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Mount an absolute-address core block. The padded arithmetic run
also bounds every instruction address before the block's exit. -/
theorem expanderAbsoluteCore_liveRun (pre post : OnlineProgram) (code : List ArithmeticInstruction)
    (n m T ticks : ℕ) (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape)
    (s : InteractionState) (hDone : s.done = false)
    (hActive : ((arithmeticStep (List.replicate pre.length .halt ++ code))^[ticks] s.machine).halted = false) :
    let p := List.replicate pre.length ArithmeticInstruction.halt ++ code
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let step := onlineStep P n m 0 T eps G true S tape
    (∀ i ≤ ticks, step^[i] s = {s with machine := (arithmeticStep p)^[i] s.machine, work := s.work + i}) ∧
    ∀ i < ticks, pre.length ≤ (step^[i] s).machine.pc ∧ (step^[i] s).machine.pc < pre.length + code.length := by
  let leading : List ArithmeticInstruction := List.replicate pre.length .halt
  let p := leading ++ code
  let P := pre ++ code.map OnlineInstruction.core ++ post
  let raw (i : ℕ) := (arithmeticStep p)^[i] s.machine
  let step := onlineStep P n m 0 T eps G true S tape
  have len : leading.length = pre.length := by simp [leading]
  have range (i : ℕ) (hi : i < ticks) : pre.length ≤ (raw i).pc ∧ (raw i).pc < p.length := by
    have liveUntil := arithmeticRun_live_prefix p s.machine ticks hActive
    have hLower : pre.length ≤ (raw i).pc := by
      by_contra! lower
      have hFetch : p[(raw i).pc]? = some .halt := by
        change (leading ++ code)[(raw i).pc]? = _
        rw [List.getElem?_append_left (by simpa only [len] using lower)]
        simp [leading, lower]
      have next := liveUntil (i + 1) (by omega)
      change (raw (i + 1)).halted = false at next
      dsimp only [raw] at hFetch next
      rw [Function.iterate_succ_apply'] at next
      simp [arithmeticStep, liveUntil i hi.le, hFetch] at next
    exact ⟨hLower, arithmeticRun_live_addresses p s.machine ticks hActive i hi⟩
  have matchStep (i : ℕ) (hi : i < ticks) :
      step {s with machine := raw i, work := s.work + i} =
        {s with machine := raw (i + 1), work := s.work + (i + 1)} := by
    obtain ⟨hLo, hHi⟩ := range i hi
    obtain ⟨op, fetch⟩ : ∃ op, p[(raw i).pc]? = some op :=
      ⟨p[(raw i).pc], List.getElem?_eq_getElem hHi⟩
    have hRaw : code[(raw i).pc - pre.length]? = some op := by
      change (leading ++ code)[(raw i).pc]? = some op at fetch
      rwa [List.getElem?_append_right (by rwa [len]), len] at fetch
    have hTable : (raw i).pc - pre.length < code.length := (List.getElem?_eq_some_iff.mp hRaw).1
    have hFetch : P[(raw i).pc]? = some (.core op) := by
      unfold P
      rw [List.append_assoc, List.getElem?_append_right hLo,
        List.getElem?_append_left (by simpa only [List.length_map]), List.getElem?_map, hRaw]
      rfl
    have live := arithmeticRun_live_prefix p s.machine ticks hActive i hi.le
    have core : (onlineCoreCode P)[(raw i).pc]? = some op := by
      simp only [onlineCoreCode, List.getElem?_map, hFetch, Option.map_some]
    have hNext : raw (i + 1) = arithmeticStep p (raw i) := by simp only [raw, Function.iterate_succ_apply']
    change (raw i).halted = false at live
    have equiv : arithmeticStep (onlineCoreCode P) (raw i) = arithmeticStep p (raw i) := by
      have fetch' : p[(raw i).pc]? = some op := fetch
      simp only [arithmeticStep, core, fetch', live, Bool.false_eq_true, if_false]
    unfold onlineCoreCode at equiv
    simp only [step, onlineStep, hDone, live, hFetch, Bool.false_eq_true, or_self,
      if_false, hNext, Nat.add_assoc]
    exact congrArg (fun machine => {s with machine := machine, work := s.work + (i + 1), done := false}) equiv
  have run (i : ℕ) (hi : i ≤ ticks) : step^[i] s = {s with machine := raw i, work := s.work + i} := by
    induction i with
    | zero => simp [raw]
    | succ i ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        exact matchStep i (by omega)
  refine ⟨run, ?_⟩
  intro i hi
  change pre.length ≤ (step^[i] s).machine.pc ∧ (step^[i] s).machine.pc < pre.length + code.length
  rw [run i hi.le]
  have inside := range i hi
  simpa only [p, List.length_append, len] using inside

/-- Run the verified resume-table search at its physical address. A halt
prefix in the arithmetic simulation proves that no intermediate step
can return to the child before the table has matched the saved PC. -/
theorem expanderResumeDispatch_online (pre post : OnlineProgram) (before after : List ℕ)
    (target n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape)
    (s : InteractionState) (hPC : s.machine.pc = pre.length) (hLive : s.machine.halted = false)
    (hDone : s.done = false) (hTarget : s.machine.nr 54 = target)
    (hBefore : ∀ j ∈ before, j < target) :
    let table := resumeDispatchCode pre.length (before ++ target :: after)
    let P := pre ++ table.map OnlineInstruction.core ++ post
    let ticks := 2 * before.length + 3
    let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
    t.machine.pc = target ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
      (∀ j ≠ 55, t.machine.nr j = s.machine.nr j) ∧
      ∀ pc, activeChildState t.machine pc = activeChildState s.machine pc := by
  let table := resumeDispatchCode pre.length (before ++ target :: after)
  let leading : List ArithmeticInstruction := List.replicate pre.length .halt
  let p := leading ++ table
  let P := pre ++ table.map OnlineInstruction.core ++ post
  let ticks := 2 * before.length + 3
  let raw (i : ℕ) := (arithmeticStep p)^[i] s.machine
  let step := onlineStep P n m 0 T eps G true S tape
  have len : leading.length = pre.length := by simp [leading]
  have certified := resumeDispatchCode_correct leading before after target s.machine
    (hPC.trans len.symm) hLive hTarget hBefore
  dsimp only at certified
  rw [len] at certified
  obtain ⟨hEnd, hActive, hNat, hReal, hRR, hReg⟩ := certified
  have run := (expanderAbsoluteCore_liveRun pre post table n m T ticks eps G S tape s hDone hActive).1
  dsimp only
  rw [show (onlineStep P n m 0 T eps G true S tape)^[ticks] s = _ from run ticks le_rfl]
  refine ⟨hEnd, hActive, rfl, hNat, hReal, hRR, hReg, ?_⟩
  intro pc
  exact expanderActiveChildState_frame pc (hReg 1 (by decide)) (hReg 2 (by decide)) (hReg 56 (by decide))
    (hActive.trans hLive.symm) (fun j hj => ⟨hReg j (by omega), congrFun hRR j⟩)
    (fun i _ => ⟨congrFun hNat i, congrFun hReal i⟩)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Forward the valid deletion already delivered by the outer game into
the active child's virtual input. This does not consult the strategy
again and does not add an output or consume a draw. -/
theorem expanderDeliverChild_correct (pre post : OnlineProgram) (n m T : ℕ)
    (eps eta : ℝ) (G birth : Graph) (S : Strategy) (tape : BucketTape)
    (s : InteractionState) (id : ℕ) (message : EncodedUpdate)
    (hPC : s.machine.pc = pre.length) (hActive : s.machine.halted = false) (hDone : s.done = false)
    (hMessage : s.message = ([1, id], []))
    (hInput : ChildInputArrays s.machine n birth.length eta birth message)
    (hSep : s.machine.nr 17 + s.machine.nr 21 ≤ s.machine.nr 19)
    (hRoom : s.machine.nr 19 + 2 ≤ s.machine.nr 56) :
    let P := embedCoreBlock (pre ++ expanderReadDeletion) childDeletionCode post
    let t := (onlineStep P n m 0 T eps G true S tape)^[8] s
    t.machine.pc = pre.length + 8 ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + 8} ∧
      ChildInputArrays t.machine n birth.length eta birth ([1, id], []) ∧
      (∀ j ≥ s.machine.nr 56, t.machine.nm j = s.machine.nm j) ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j ∉ ([8, 9, 15, 23, 24] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      t.machine.rr = s.machine.rr ∧
      (∀ j < s.machine.nr 19, t.machine.nm j = s.machine.nm j) := by
  let P := embedCoreBlock (pre ++ expanderReadDeletion) childDeletionCode post
  let step := onlineStep P n m 0 T eps G true S tape
  let u : InteractionState := {s with work := s.work + 2, machine := {
    s.machine with pc := 0, nr := Function.update (Function.update s.machine.nr 8 1) 15 id}}
  have hFetch (i : ℕ) (hi : i < 2) : P[pre.length + i]? = expanderReadDeletion[i]? := by
    unfold P embedCoreBlock
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [expanderReadDeletion] using hi)]
  have h0 : P[pre.length]? = some (.core (.natConst 8 1)) := by simpa [expanderReadDeletion] using hFetch 0 (by decide)
  have h1 : P[pre.length + 1]? = some (.updateNat 15 8) := by simpa [expanderReadDeletion] using hFetch 1 (by decide)
  have hRead : step^[2] s = {u with machine := shiftPC (pre ++ expanderReadDeletion).length u.machine} := by
    simp [step, onlineStep, arithmeticStep, onlineCoreCode, List.getElem?_map, Function.iterate_succ_apply',
      h0, h1, hPC, hActive, hDone, hMessage, u, shiftPC, expanderReadDeletion, Nat.add_assoc]
  have hReady : ChildInputArrays u.machine n birth.length eta birth message := by
    rcases hInput with ⟨hN, hR, hU, hV, hSpace⟩
    refine ⟨hN, hR, hU, hV, ?_⟩
    intro j hlo hhi
    simpa [u, Function.update_of_ne (show j ≠ 8 by omega), Function.update_of_ne (show j ≠ 15 by omega),
      Function.update_of_ne (show j + 4 ≠ 8 by omega), Function.update_of_ne (show j + 4 ≠ 15 by omega)] using
      hSpace j hlo hhi
  obtain ⟨hInputs, hEnd, hLive, hReal, hRReg, hNat, hRegs⟩ := childDeletionCode_correct u.machine rfl hActive
    hReady hSep hRoom
  let after := (arithmeticStep childDeletionCode)^[6] u.machine
  have hId : u.machine.nr 15 = id := by simp [u]
  change ChildInputArrays after n birth.length eta birth ([1, u.machine.nr 15], []) at hInputs
  rw [hId] at hInputs
  have hMounted := embedCoreBlock_liveRun (pre ++ expanderReadDeletion) childDeletionCode post
    n m 0 T eps G true S tape u 6 hDone hLive
  have hRun : step^[8] s =
      {u with machine := shiftPC (pre ++ expanderReadDeletion).length after, work := u.work + 6} := by
    rw [show (8 : ℕ) = 6 + 2 from rfl, Function.iterate_add_apply, hRead]
    exact hMounted
  change let t := step^[8] s; _
  dsimp only
  rw [hRun]
  have hShifted : ChildInputArrays (shiftPC (pre ++ expanderReadDeletion).length after)
      n birth.length eta birth ([1, id], []) := by
    rcases hInputs with ⟨hInitN, hInitR, hUpdateN, hUpdateR, hReserved⟩
    exact ⟨hInitN, hInitR, hUpdateN, hUpdateR, hReserved⟩
  refine ⟨?_, hLive, ?_, hShifted, ?_, hReal, ?_, hRReg, ?_⟩
  · change (pre ++ expanderReadDeletion).length + after.pc = pre.length + 8
    rw [show after.pc = 6 from hEnd]
    simp [expanderReadDeletion, Nat.add_assoc]
  · simp [u, Nat.add_assoc]
  · intro j hj
    exact hNat j (Or.inr (hRoom.trans hj))

  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    exact (hRegs j hj.1 hj.2.1 hj.2.2.2.1 hj.2.2.2.2).trans (by simp [u, hj.1, hj.2.2.1])
  · intro j hj
    exact hNat j (Or.inl hj)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderDeliveryReset_correct (s : ArithmeticState)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hSlot : 0 < s.nr 1) :
    let t := (arithmeticStep expanderDeliveryResetCode)^[8 * s.nr 2 + 25] s
    t.pc = 31 ∧ t.halted = false ∧ t.nr 63 = 1 ∧ t.nr 40 = t.nr 35 ∧
      t.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ ChildLogConfigured t ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ∉ ([0, 3, 4, 5, 6, 8, 35, 38, 40, 41, 63] : List ℕ) → t.nr j = s.nr j) := by
  let P := expanderDeliveryResetCode
  let step := arithmeticStep P
  let initial := {s with nr := Function.update s.nr 63 1}
  have hFirst : step s = shiftPC 1 initial := by
    simp [step, P, expanderDeliveryResetCode, arithmeticStep, hPC, hLive, initial, shiftPC]
  have hFrame (ticks j : ℕ) (hj : j ∉ ([0, 3, 4, 5, 6, 8, 35, 38, 40, 41, 63] : List ℕ)) :
      (step^[ticks] s).nr j = s.nr j := by
    apply arithmeticRegister_frame P false j _ s ticks
    intro op ho hw
    have hm := List.mem_map_of_mem (f := writtenRegister) ho
    rw [hw] at hm
    simp [P, expanderDeliveryResetCode, storeLogArenaCode, contextAddressCode,
      logPointerSetup, resetStoreLogCode, relocateBranch, writtenRegister] at hm hj
    tauto
  let bodyTime := 2 * (4 * s.nr 2 + 6) + 10
  let v := (arithmeticStep storeLogArenaCode)^[bodyTime] initial
  have hCore := storeLogArena_correct initial hPC hLive
  have hBits : initial.nr 2 = s.nr 2 := by simp [initial]
  dsimp only at hCore
  rw [hBits] at hCore
  obtain ⟨hAt, hActive, hCtx, hShift, hBase, hHead, hPtr, hStride, hNat, hReal, hReg⟩ := hCore
  have hMounted : step^[bodyTime] (shiftPC 1 initial) = shiftPC 1 v := by
    have h := relocateBranch_liveRun [.natConst 63 1] storeLogArenaCode [.natConst 8 0, .natAdd 35 40 8]
      initial bodyTime hActive
    simpa only [step, P, expanderDeliveryResetCode, List.length_cons, List.length_nil,
      Nat.zero_add, v] using h
  have hStable : v.nr 63 = initial.nr 63 := by
    apply arithmeticRegister_frame storeLogArenaCode false 63 _ initial bodyTime
    intro op ho hw
    have hm := List.mem_map_of_mem (f := writtenRegister) ho
    rw [hw] at hm
    simp [storeLogArenaCode, contextAddressCode, logPointerSetup, resetStoreLogCode,
      relocateBranch, writtenRegister] at hm
  have hInitial63 : v.nr 63 = 1 := by simpa [initial] using hStable
  have hPos : 1 + v.pc = 29 := by rw [show v.pc = 28 from hAt]
  change v.halted = false at hActive
  have hTail : step^[2] (shiftPC 1 v) =
      {v with pc := 31, nr := Function.update (Function.update v.nr 8 0) 35 (v.nr 40)} := by
    have h29 : P[29]? = some (.natConst 8 0) := rfl
    have h30 : P[30]? = some (.natAdd 35 40 8) := rfl
    simp [step, Function.iterate_succ_apply', arithmeticStep, shiftPC, hPos, hActive, h29, h30]
  have hBody : step^[bodyTime+1] s = shiftPC 1 v := by
    rw [Function.iterate_add_apply step bodyTime 1, Function.iterate_one, hFirst, hMounted]
  have hWhole : step^[8 * s.nr 2 + 25] s =
      {v with pc := 31, nr := Function.update (Function.update v.nr 8 0) 35 (v.nr 40)} := by
    rw [show 8 * s.nr 2 + 25 = 2 + (bodyTime + 1) by dsimp [bodyTime]; omega,
      Function.iterate_add_apply step 2 _, hBody, hTail]
  have hPtr' : v.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 := hPtr.trans hHead
  dsimp only
  rw [hWhole]
  refine ⟨rfl, hActive, by simpa using hInitial63, by simp, hPtr', ?_, hNat, hReal, hReg, ?_⟩
  · have hc : v.nr 1 = s.nr 1 := hCtx
    have hb : v.nr 2 = s.nr 2 := hShift.trans hBits
    have hbase : v.nr 56 = s.nr 56 := hBase
    change v.nr 41 = 8 * 2 ^ s.nr 2 at hStride
    refine ⟨?_, ?_, ⟨0, ?_⟩⟩
    · change 0 < v.nr 1
      rwa [hc]
    · change v.nr 41 = 8 * 2 ^ v.nr 2
      rwa [hb]
    · change v.nr 40 = ledgerLogAddress (v.nr 2) (v.nr 56) 0
      rwa [hb, hbase]
  · intro j hj
    change ({v with pc := 31, nr := Function.update (Function.update v.nr 8 0) 35 (v.nr 40)}).nr j = s.nr j
    rw [← hWhole]
    exact hFrame _ j hj

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem inputArrays_of_same_fields {s t : ArithmeticState} {n m : ℕ}
    {eta : ℝ} {G : Graph} {msg : EncodedUpdate}
    (input : ChildInputArrays s n m eta G msg) (hNat : t.nm = s.nm) (hReal : t.rm = s.rm)
    (hRegisters : ∀ j, 17 ≤ j ∧ j ≤ 24 ∨ j = 56 → t.nr j = s.nr j) :
    ChildInputArrays t n m eta G msg := by
  have keep (j : ℕ) (hj : 17 ≤ j ∧ j ≤ 24) := hRegisters j (Or.inl hj)
  have reserved := hRegisters 56 (Or.inr rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hNat, keep 17 (by decide), keep 21 (by decide)] using input.initN
  · simpa only [hReal, keep 18 (by decide), keep 22 (by decide)] using input.initR
  · simpa only [hNat, keep 19 (by decide), keep 23 (by decide)] using input.updateN
  · simpa only [hReal, keep 20 (by decide), keep 24 (by decide)] using input.updateR
  · intro j hlo hhi
    rw [keep j (by omega), keep (j+4) (by omega), reserved]
    exact input.reserved j hlo hhi

/-- After a valid outer deletion, the publication block installs that
message, resets the log, and enters the dispatcher for the saved child
continuation. The private child data banks remain untouched. -/
theorem expanderPhasePublish_reaches_resume (pre post : OnlineProgram) (resume n m T : ℕ)
    (eps eta : ℝ) (G birth : Graph) (S : Strategy) (tape : BucketTape)
    (s : InteractionState) (id : ℕ) (prior : EncodedUpdate)
    (hPC : s.machine.pc = pre.length + 1) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hMessage : s.message = ([1, id], [])) (hSlot : 0 < s.machine.nr 1)
    (hInput : ChildInputArrays s.machine n birth.length eta birth prior)
    (hSep : s.machine.nr 17 + s.machine.nr 21 ≤ s.machine.nr 19)
    (hRoom : s.machine.nr 19 + 2 ≤ s.machine.nr 56) :
    let P := pre ++ expanderPhasePublish pre.length resume ++ post
    let ticks := 1 + ((8 * s.machine.nr 2 + 25) + 8)
    let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
    t.machine.pc = resume ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      ChildInputArrays t.machine n birth.length eta birth ([1, id], []) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 54 = s.machine.nr 54 ∧
      t.machine.nr 63 = 1 ∧ t.machine.nr 35 = t.machine.nr 40 ∧
      (∀ a ≥ s.machine.nr 56, t.machine.nm a = s.machine.nm a) ∧
      t.machine.rm = s.machine.rm ∧
      (∀ pc, activeChildState t.machine pc = activeChildState s.machine pc) ∧
      t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 ∧
      (∀ j ∈ ([1, 2, 17, 18, 19, 20, 21, 22, 56, 57, 60, 61, 62] : List ℕ),
        t.machine.nr j = s.machine.nr j) ∧
      (∀ j < s.machine.nr 19, t.machine.nm j = s.machine.nm j) := by
  let P := pre ++ expanderPhasePublish pre.length resume ++ post
  let step := onlineStep P n m 0 T eps G true S tape
  let before := pre ++ [.yield]
  let reads := before ++ expanderReadDeletion
  let delivered := embedCoreBlock reads childDeletionCode []
  let suffix := [.core (.jump resume)] ++ post
  let reset := (expanderDeliveryResetCode.map fun op => .core (relocateBranch delivered.length op)) ++ suffix
  have hBefore : before.length = pre.length + 1 := by simp [before]
  have hLength : delivered.length = pre.length + 9 := by
    simp [delivered, reads, before, expanderReadDeletion, childDeletionCode, embedCoreBlock] <;> omega
  have hChildBody : childDeletionCode.map (relocateBranch reads.length) = childDeletionCode := rfl
  have hLayout : P = embedCoreBlock reads childDeletionCode reset := by
    simp [P, expanderPhasePublish, embedCoreBlock, before, reads, reset, delivered, suffix,
      expanderReadDeletion, childDeletionCode, relocateBranch, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm]
  have hDelivery := expanderDeliverChild_correct before reset n m T eps eta G birth S tape s id prior
    (hPC.trans hBefore.symm) hLive hDone hMessage hInput hSep hRoom
  dsimp only at hDelivery
  rw [← hLayout] at hDelivery
  let u := step^[8] s
  obtain ⟨hUPc, hULive, hUState, hUInput, hUNat, hUReal, hUFrame, hURR, hUOutput⟩ := hDelivery
  have hUAt : u.machine.pc = delivered.length := by
    rw [hLength]
    exact hUPc.trans (by rw [hBefore])
  let raw := {u with machine := {u.machine with pc := 0}}
  have hShift : {raw with machine := shiftPC delivered.length raw.machine} = u := by
    simp [raw, shiftPC, ← hUAt]
  have hUDone : u.done = false := by
    have doneEq := congrArg InteractionState.done hUState
    change u.done = s.done at doneEq
    exact doneEq.trans hDone
  have hUContext : u.machine.nr 1 = s.machine.nr 1 := hUFrame 1 (by decide)
  have hUBits : u.machine.nr 2 = s.machine.nr 2 := hUFrame 2 (by decide)
  have hCore := expanderDeliveryReset_correct raw.machine rfl hULive (hUContext.symm ▸ hSlot)
  have hBits : raw.machine.nr 2 = s.machine.nr 2 := hUBits
  dsimp only at hCore
  rw [hBits] at hCore
  obtain ⟨hExit, hActive, hFlag, hCursor, zeroLog, hLog, hNat, hReal, hRR, hFrame⟩ := hCore
  have hPlacement : P = embedCoreBlock delivered expanderDeliveryResetCode suffix := by
    rw [hLayout, show reset = (expanderDeliveryResetCode.map fun op =>
        .core (relocateBranch delivered.length op)) ++ suffix from rfl]
    simp [delivered, embedCoreBlock, List.append_assoc]
  let resetTicks := 8 * s.machine.nr 2 + 25
  let done := (arithmeticStep expanderDeliveryResetCode)^[resetTicks] raw.machine
  let v : InteractionState := {raw with machine := shiftPC delivered.length done, work := raw.work + resetTicks}
  have hReset : step^[resetTicks] u = v := by
    have h := embedCoreBlock_liveRun delivered expanderDeliveryResetCode suffix n m 0 T eps G true S tape
      raw resetTicks hUDone hActive
    simpa only [step, hPlacement, hShift, v, done] using h
  have hIsCore : P[v.machine.pc]? = some (.core (.jump resume)) := by
    rw [hPlacement]
    change (embedCoreBlock delivered expanderDeliveryResetCode suffix)[delivered.length + done.pc]? = _
    have pcDone : done.pc = 31 := hExit
    rw [pcDone]
    let front := embedCoreBlock delivered expanderDeliveryResetCode []
    have hFront : front.length = delivered.length + 31 := by simp [front, embedCoreBlock, expanderDeliveryResetCode, storeLogArenaCode_length]
    rw [show embedCoreBlock delivered expanderDeliveryResetCode suffix = front ++ suffix by
      simp only [front, embedCoreBlock, List.append_nil]]
    rw [← hFront, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hVLive : v.machine.halted = false := hActive
  have hVDone : v.done = false := hUDone
  have jump : step v = {v with machine := {v.machine with pc := resume}, work := v.work + 1} := by
    change onlineStep P n m 0 T eps G true S tape v = _
    rw [onlineStep_core_fetch P n m 0 T eps G true S tape v (.jump resume) hVDone hVLive hIsCore]
    have fetch : (onlineCoreCode P)[v.machine.pc]? = some (.jump resume) := by
      simp only [onlineCoreCode, List.getElem?_map, hIsCore, Option.map_some]
    simp [arithmeticStep, hVLive, fetch]
  have hControl (j : ℕ) (hj : 17 ≤ j ∧ j ≤ 24 ∨ j = 56) : v.machine.nr j = u.machine.nr j := by
    apply hFrame
    simp
    omega
  have hArrays : ChildInputArrays v.machine n birth.length eta birth ([1, id], []) :=
    inputArrays_of_same_fields hUInput hNat hReal hControl
  dsimp only
  rw [Function.iterate_add_apply step 1 _, Function.iterate_add_apply step resetTicks 8,
    Function.iterate_one, hReset, jump]
  rcases hArrays with ⟨a, b, c, d, e⟩
  refine ⟨rfl, hVLive, ?_, ⟨a,b,c,d,e⟩, ?_, ?_, hFlag, hCursor.symm, ?_, hReal.trans hUReal, ?_, ?_, ?_, ?_⟩
  · change u = {s with machine := u.machine, work := s.work + 8} at hUState
    have g : u.G = s.G := by simpa only using congrArg InteractionState.G hUState
    have msg : u.message = s.message := by simpa only using congrArg InteractionState.message hUState
    have hist : u.history = s.history := by simpa only using congrArg InteractionState.history hUState
    have outputs : u.outputs = s.outputs := by simpa only using congrArg InteractionState.outputs hUState
    have pending : u.done = s.done := by simpa only using congrArg InteractionState.done hUState
    have work : u.work = s.work + 8 := congrArg InteractionState.work hUState
    simp [v, raw, g, msg, hist, outputs, pending, work, resetTicks,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · exact ⟨hLog.active, hLog.stride, hLog.cursor⟩
  · exact (hFrame 54 (by decide)).trans (hUFrame 54 (by decide))
  · exact fun j hj => (congrFun hNat j).trans (hUNat j hj)
  · intro pc
    apply expanderActiveChildState_frame pc
    · exact (hFrame 1 (by decide)).trans (hUFrame 1 (by decide))
    · exact (hFrame 2 (by decide)).trans (hUFrame 2 (by decide))
    · exact (hFrame 56 (by decide)).trans (hUFrame 56 (by decide))
    · exact hVLive.trans hLive.symm
    · intro j hj
      exact ⟨(hFrame j (by simp; omega)).trans (hUFrame j (by simp; omega)),
        congrFun (hRR.trans hURR) j⟩
    · intro j hj
      exact ⟨(congrFun hNat j).trans (hUNat j hj), congrFun (hReal.trans hUReal) j⟩

  · change done.nr 40 = ledgerLogAddress (done.nr 2) (done.nr 56) 0
    rw [hFrame 2 (by decide), hFrame 56 (by decide), hBits]
    exact zeroLog
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact (hFrame j (by simp; omega)).trans (hUFrame j (by simp; omega))
  · intro j hj
    exact (congrFun hNat j).trans (hUOutput j hj)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Coordinator work with no draws runs unchanged in the routed tape
model, even when it changes the selected context. -/
theorem expander_routed_no_draw (slots : ℕ) (P : OnlineProgram) (n m T : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (ticks : ℕ) :
    let selected := tapes (schedulerActiveSlot slots s)
    let tape := schedulerSegmentTape (fun _ => 0) selected s.history.2.2.length 0
    let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
    t.history.2.2.length = s.history.2.2.length →
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s, tapes) = (t, tapes) := by
  let j := schedulerActiveSlot slots s
  let tape := schedulerSegmentTape (fun _ => 0) (tapes j) s.history.2.2.length 0
  let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
  dsimp only
  intro hCount
  change t.history.2.2.length = s.history.2.2.length at hCount
  have hStream : tapes j = fun i => tape (s.history.2.2.length + i) := by
    funext i
    simp [tape, schedulerSegmentTape_tail]
  have none := noDraw_of_equal_count P n m 0 T eps G true S tape s ticks hCount
  have hRoute := schedulerRouted_from_single slots P n m 0 T eps G true S s tapes tape ticks
    hStream (fun i hi hd => (none i hi hd).elim)
  dsimp only at hRoute ⊢
  rw [show ((onlineStep P n m 0 T eps G true S tape)^[ticks] s).history.2.2.length =
    s.history.2.2.length from hCount, ← hStream, Function.update_eq_self] at hRoute
  exact hRoute

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderStep_of_sameFetch (P Q : OnlineProgram) (n m T : ℕ) (eps : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (fetch : P[s.machine.pc]? = Q[s.machine.pc]?) :
    onlineStep P n m 0 T eps G dec S tape s = onlineStep Q n m 0 T eps G dec S tape s := by
  cases rhs : Q[s.machine.pc]? with
  | none =>
      rw [rhs] at fetch
      simp only [onlineStep, fetch, rhs]
  | some op =>
      rw [rhs] at fetch
      cases op <;> simp only [onlineStep, fetch, rhs, arithmeticStep, List.getElem?_map, Option.map_some]

/-- Use a halted prefix and an omitted suffix to verify the address
range of a private execution. Replacing those excluded instructions
then preserves the entire routed prefix, including unread tapes. -/
theorem expanderRouted_interval (pre body post : OnlineProgram) (slots n m T ticks : ℕ)
    (eps : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (start : InteractionState × (Fin (slots + 1) → BucketTape)) :
    let pad : OnlineProgram := List.replicate pre.length (.core .halt)
    let P := pad ++ body
    let Q := pre ++ body ++ post
    let routed (R : OnlineProgram) :=
      optionalSchedulerDraw (schedulerDrawStates R)
        (fun u x => onlineStep R n m 0 T eps G dec S (fun _ => x) u)
        (fun u => popActivationTape (schedulerActiveSlot slots u))
    (((routed P)^[ticks]) start).1.done = false →
    (((routed P)^[ticks]) start).1.machine.halted = false →
    (∀ i ≤ ticks, ((routed Q)^[i]) start = ((routed P)^[i]) start) ∧
    ∀ i < ticks, pre.length ≤ (((routed P)^[i]) start).1.machine.pc ∧
      (((routed P)^[i]) start).1.machine.pc < pre.length + body.length := by
  let pad : OnlineProgram := List.replicate pre.length (.core .halt)
  let P := pad ++ body
  let Q := pre ++ body ++ post
  let routed (R : OnlineProgram) :=
    optionalSchedulerDraw (schedulerDrawStates R)
      (fun u x => onlineStep R n m 0 T eps G dec S (fun _ => x) u)
      (fun u => popActivationTape (schedulerActiveSlot slots u))
  let trace i := ((routed P)^[i]) start
  change (trace ticks).1.done = false → (trace ticks).1.machine.halted = false → _
  intro hDone hLive
  have hPad : pad.length = pre.length := List.length_replicate
  have frozen (p : InteractionState × (Fin (slots + 1) → BucketTape))
      (stopped : p.1.done = true ∨ p.1.machine.halted = true) : routed P p = p := by
    have notDraw : p.1 ∉ schedulerDrawStates P := by
      intro hit
      rcases stopped with h | h
      · simp [schedulerDrawStates, h] at hit
      · simp [schedulerDrawStates, h] at hit
    dsimp only [routed]
    rw [optionalSchedulerDraw, if_neg notDraw]
    simp [onlineStep, stopped]
  have active (i : ℕ) (hi : i ≤ ticks) :
      (trace i).1.done = false ∧ (trace i).1.machine.halted = false := by
    by_contra! h
    have stopped : (trace i).1.done = true ∨ (trace i).1.machine.halted = true := by
      cases hD : (trace i).1.done <;> cases hL : (trace i).1.machine.halted <;> simp_all
    have stay : trace ticks = trace i := by
      have split : ticks = (ticks - i) + i := by omega
      change (routed P)^[ticks] start = trace i
      rw [split, Function.iterate_add_apply]
      exact Function.iterate_fixed (frozen (trace i) stopped) _
    rw [← stay] at stopped
    simp [hDone, hLive] at stopped
  have inside (i : ℕ) (hi : i < ticks) :
      pre.length ≤ (trace i).1.machine.pc ∧ (trace i).1.machine.pc < pre.length + body.length := by
    let p := trace i
    have hp : p.1.done = false ∧ p.1.machine.halted = false := active i hi.le
    have hNext := (active (i + 1) (Nat.succ_le_of_lt hi)).2
    change (trace (i + 1)).1.machine.halted = false at hNext
    have successor : trace (i + 1) = routed P p := by
      simp only [trace, Function.iterate_succ_apply', p]
    rw [successor] at hNext
    have exclude (bad : P[p.1.machine.pc]? = none ∨ P[p.1.machine.pc]? = some (.core .halt)) : False := by
      rcases bad with fetch | fetch <;>
        simp [routed, optionalSchedulerDraw, schedulerDrawStates, hp.1, hp.2,
          onlineStep, fetch, arithmeticStep, List.getElem?_map] at hNext
    constructor
    · by_contra! below
      apply exclude
      right
      change (pad ++ body)[p.1.machine.pc]? = _
      rw [List.getElem?_append_left (by rw [hPad]; exact below)]
      change p.1.machine.pc < pre.length at below
      simp [pad, below]
    · by_contra! above
      apply exclude
      left
      apply List.getElem?_eq_none_iff.mpr
      simpa only [P, List.length_append, hPad] using above
  refine ⟨?_, inside⟩
  intro i hi
  change (routed Q)^[i] start = trace i
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have successor : trace (i + 1) = routed P (trace i) := by
        simp only [trace, Function.iterate_succ_apply']
      rw [successor]
      obtain ⟨lower, upper⟩ := inside i (by omega)
      let p := trace i
      have same : Q[p.1.machine.pc]? = P[p.1.machine.pc]? := by
        change (pre ++ body ++ post)[p.1.machine.pc]? = (pad ++ body)[p.1.machine.pc]?
        calc
          _ = ((pre ++ body) ++ post)[p.1.machine.pc]? := by simp only [List.append_assoc]
          _ = _ := by
            rw [List.getElem?_append_left (by simpa only [List.length_append] using upper),
              List.getElem?_append_right lower, List.getElem?_append_right (by rw [hPad]; exact lower), hPad]
      have draw : p.1 ∈ schedulerDrawStates Q ↔ p.1 ∈ schedulerDrawStates P := by
        simp only [schedulerDrawStates, Set.mem_setOf_eq, same]
      dsimp only [routed]
      by_cases h : p.1 ∈ schedulerDrawStates P
      · rw [optionalSchedulerDraw, optionalSchedulerDraw, if_pos (draw.mpr h), if_pos h]
        exact Prod.ext (expanderStep_of_sameFetch Q P n m T eps G dec S
          (fun _ => (popActivationTape (schedulerActiveSlot slots p.1) p.2).1) p.1 same) rfl
      · rw [optionalSchedulerDraw, optionalSchedulerDraw, if_neg (fun hQ => h (draw.mp hQ)), if_neg h]
        exact Prod.ext (expanderStep_of_sameFetch Q P n m T eps G dec S (fun _ => 0) p.1 same) rfl

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The linked driver publishes exactly the certified frame and advances
the outer deletion game without reading any phase tape. -/
theorem expanderCoordinator_publishRouted (D q K n m T slots : ℕ) (eps phi rho eta : ℝ)
    (G : Graph) (S : Strategy) (B : ResourceBounds) (s : InteractionState)
    (tapes : Fin (slots + 1) → BucketTape) (firstWork : ℕ)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).publication)
    (hOpen : s.done = false) (hLive : s.machine.halted = false) (hValid : ValidGraph n s.G)
    (hPrevious : ∀ j o, s.outputs[j]? = some o →
      expanderPublishedFrame B n m j firstWork eps phi rho eta o)
    (hCurrent : expanderPublishedFrame B n m s.outputs.length firstWork eps phi rho eta
      ⟨s.G, readOutput s.machine, s.work + 1⟩)
    (hFirst : s.outputs.head?.map Snapshot.work = some firstWork ∨
      s.outputs = [] ∧ firstWork = s.work + 1)
    (hInit : (firstWork : ℝ) ≤ initBudget B n m eps) :
    let P := expanderCoordinatorProgram D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := (routed (s, tapes)).1
    (routed (s, tapes)).2 = tapes ∧ t.machine = {s.machine with pc := s.machine.pc + 1} ∧
      t.work = s.work + 1 ∧
      (∀ j o, t.outputs[j]? = some o → expanderPublishedFrame B n m j firstWork eps phi rho eta o) ∧
      t.outputs.head?.map Snapshot.work = some firstWork ∧
      t.history.2.2 = s.history.2.2 ∧
      t.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      (t ∈ expanderTerminal B n m eps phi rho eta ∨
        ∃ id, t.done = false ∧ t.message = ([1, id], []) ∧
          deliver n m 0 true s.G ([1, id], []) = some t.G ∧ ValidGraph n t.G ∧
          t.G.length + 1 = s.G.length ∧ ExpanderInputs n phi rho t.G) := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  obtain ⟨pre, post, length, layout⟩ := expanderCoordinator_publicationLayout D q K
  have atYield : P[s.machine.pc]? = some .yield := by
    change (expanderCoordinatorProgram D q K)[s.machine.pc]? = _
    rw [layout, hPC, ← length, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨out, work, noDraw, machine, _⟩ := expanderPublicYield_step P n m T eps G S tape s hOpen hLive atYield hValid
  have step := expander_routed_no_draw slots P n m T eps G S s tapes 1
    (by rw [Function.iterate_one, noDraw])
  dsimp only at step ⊢
  rw [Function.iterate_one, Function.iterate_one] at step
  rw [step]
  obtain ⟨frames, first, stop⟩ := expanderPublishFrame_step P B n m T eps phi rho eta G S tape s firstWork
    hOpen hLive atYield hValid hPrevious hCurrent hFirst hInit
  exact ⟨rfl, machine, work, frames, first, noDraw, out, stop⟩

/-- Forward an accepted deletion in the linked driver. Its body reaches
the actual resume table with the child's saved virtual state untouched. -/
theorem expanderCoordinator_receiveRouted (D q K n m T slots : ℕ) (eps eta : ℝ)
    (G birth : Graph) (S : Strategy) (s : InteractionState) (id : ℕ) (prior : EncodedUpdate)
    (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).publication + 1)
    (hLive : s.machine.halted = false) (hDone : s.done = false) (hMessage : s.message = ([1, id], []))
    (hSlot : 0 < s.machine.nr 1) (hInput : ChildInputArrays s.machine n birth.length eta birth prior)
    (hSep : s.machine.nr 17 + s.machine.nr 21 ≤ s.machine.nr 19)
    (hRoom : s.machine.nr 19 + 2 ≤ s.machine.nr 56) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let ticks := 1 + ((8 * s.machine.nr 2 + 25) + 8)
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[ticks]) (s, tapes)).1
    ((routed^[ticks]) (s, tapes)).2 = tapes ∧
      t.machine.pc = A.resume ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      ChildInputArrays t.machine n birth.length eta birth ([1, id], []) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 54 = s.machine.nr 54 ∧
      t.machine.nr 63 = 1 ∧ t.machine.nr 35 = t.machine.nr 40 ∧
      (∀ pc, activeChildState t.machine pc = activeChildState s.machine pc) ∧
      t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 ∧
      (∀ j ∈ ([1, 2, 17, 18, 19, 20, 21, 22, 56, 57, 60, 61, 62] : List ℕ),
        t.machine.nr j = s.machine.nr j) ∧
      (∀ j < s.machine.nr 19, t.machine.nm j = s.machine.nm j) ∧ t.machine.rm = s.machine.rm ∧
      (∀ i < ticks, let pc := ((routed^[i]) (s, tapes)).1.machine.pc
        A.publication ≤ pc ∧ pc < A.resume) ∧
      (∀ j ≥ s.machine.nr 56, t.machine.nm j = s.machine.nm j) := by
  let A := expanderCoordinatorAddresses D q K
  let P := expanderCoordinatorProgram D q K
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  let ticks := 1 + ((8 * s.machine.nr 2 + 25) + 8)
  obtain ⟨pre, post, hPre, hLayout⟩ := expanderCoordinator_publicationLayout D q K
  change pre.length = A.publication at hPre
  let pad : OnlineProgram := List.replicate pre.length (.core .halt)
  let body := expanderPhasePublish A.publication A.resume
  let short := pad ++ body
  have padLen : pad.length = pre.length := List.length_replicate
  have pos : s.machine.pc = pad.length + 1 :=
    hPC.trans (congrArg (· + 1) (hPre.symm.trans padLen.symm))
  have forwarding := expanderPhasePublish_reaches_resume pad [] A.resume n m T eps eta G birth S tape
    s id prior pos hLive hDone hMessage hSlot hInput hSep hRoom
  have code : pad ++ expanderPhasePublish pad.length A.resume ++ [] = short := by
    simp only [short, body, padLen, hPre, List.append_nil]
  dsimp only at forwarding
  rw [code] at forwarding
  obtain ⟨resume, active, state, arrays, log, saved, flag, head, high, real, virtual, zeroLog, regs, cells⟩ :=
    forwarding
  have count := congrArg (fun u : InteractionState => u.history.2.2.length) state
  have route := expander_routed_no_draw slots short n m T eps G S s tapes ticks count
  let advance (R : OnlineProgram) u x := onlineStep R n m 0 T eps G true S (fun _ => x) u
  let routed (R : OnlineProgram) := optionalSchedulerDraw (schedulerDrawStates R) (advance R)
    (fun u => popActivationTape (schedulerActiveSlot slots u))
  have shortLive : (((routed short)^[ticks]) (s, tapes)).1.machine.halted = false := by
    change (((routed short)^[ticks]) (s, tapes)).1.machine.halted = false
    rw [show (routed short)^[ticks] (s, tapes) = _ from route]
    exact active
  have shortDone : (((routed short)^[ticks]) (s, tapes)).1.done = false := by
    rw [show (routed short)^[ticks] (s, tapes) = _ from route]
    have outcome := congrArg InteractionState.done state
    exact outcome.trans hDone
  have ⟨same, inside⟩ := expanderRouted_interval pre body post slots n m T ticks eps G true S
    (s, tapes) shortDone shortLive
  have layout : P = pre ++ body ++ post := hLayout
  have hResume : pre.length + body.length = A.resume := by
    have hBase : A.resume = A.publication + (expanderPhasePublish 0 0).length := by
      unfold A expanderCoordinatorAddresses
      rfl
    have hBody : body.length = (expanderPhasePublish 0 0).length := by simp [body, expanderPhasePublish]
    rw [hPre, hBody, hBase]
  have transport (i : ℕ) (hi : i ≤ ticks) :
      (routed P)^[i] (s, tapes) = (routed short)^[i] (s, tapes) := by
    rw [layout]
    exact same i hi
  dsimp only
  change (((routed P)^[ticks]) (s, tapes)).2 = tapes ∧ _
  rw [transport ticks le_rfl, show (routed short)^[ticks] (s, tapes) = _ from route]
  refine ⟨rfl, resume, active, state, arrays, log, saved, flag, head, virtual, zeroLog, regs, cells, real, ?_, high⟩
  intro i hi
  change A.publication ≤ (((routed P)^[i]) (s, tapes)).1.machine.pc ∧
    (((routed P)^[i]) (s, tapes)).1.machine.pc < A.resume
  rw [transport i hi.le, ← hPre, ← hResume]
  exact inside i hi

theorem expanderCoordinator_resumeRouted (D q K n m T slots target : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).resume)
    (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hTarget : s.machine.nr 54 = target) (hMem : target ∈ expanderCoordinatorTargets D q K) :
    let P := expanderCoordinatorProgram D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    ∃ ticks ≤ 2 * (expanderCoordinatorTargets D q K).length + 3,
      let t := ((routed^[ticks]) (s, tapes)).1
      ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
      (∀ j ≠ 55, t.machine.nr j = s.machine.nr j) ∧
      (∀ pc, activeChildState t.machine pc = activeChildState s.machine pc) := by
  let P := expanderCoordinatorProgram D q K
  let table := expanderCoordinatorTargets D q K
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  obtain ⟨pre, post, hLen, hLayout⟩ := expanderCoordinator_resumeLayout D q K
  obtain ⟨before, after, hSplit⟩ := List.append_of_mem hMem
  have hSplit' : table = before ++ target :: after := hSplit
  have ordered : (before ++ target :: after).Pairwise (· < ·) := by
    rw [← hSplit']
    exact expanderCoordinatorTargets_sorted D q K
  have preceding (j : ℕ) (hJ : j ∈ before) : j < target :=
    (List.pairwise_append.mp ordered).2.2 _ hJ _ (by simp)
  have run := expanderResumeDispatch_online pre post before after target n m T eps G S tape s
    (hPC.trans hLen.symm) hLive hDone hTarget preceding
  have layout : P = pre ++ (resumeDispatchCode pre.length (before ++ target :: after)).map .core ++ post :=
    hLayout.trans (by rw [hLen, ← hSplit'])
  dsimp only at run
  rw [← layout] at run
  let ticks := 2 * before.length + 3
  have hTicks : ticks ≤ 2 * table.length + 3 := by
    rw [hSplit', List.length_append, List.length_cons]
    dsimp only [ticks]
    omega
  have count := congrArg (fun u : InteractionState => u.history.2.2.length) run.2.2.1
  have route := expander_routed_no_draw slots P n m T eps G S s tapes ticks count
  refine ⟨ticks, hTicks, ?_⟩
  dsimp only at route ⊢
  rw [route]
  exact ⟨rfl, run⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLoop_publish {x : ExpanderLoopInput} {tapes : x.Tapes} {tick firstWork : ℕ}
    {p : ExpanderLoopPhase x} (ready : ExpanderLoopReady x tapes tick firstWork p) :
    (x.run tapes (tick + 1)).1 ∈ expanderTerminal x.budget x.n x.m x.eps x.phi x.rho x.eta ∨
      ∃ id, ExpanderLoopDeletion x tapes tick firstWork id := by
  have h := expanderCoordinator_publishRouted x.D x.q x.strength x.n x.m x.T x.slots
    x.eps x.phi x.rho x.eta x.graph x.strategy x.budget (x.run tapes tick).1 (x.run tapes tick).2
    firstWork ready.pc ready.openState ready.live ready.valid ready.previous ready.current ready.first ready.init
  have next : x.run tapes (tick + 1) = x.step (x.run tapes tick) := by
    simp only [ExpanderLoopInput.run, Function.iterate_succ_apply']
  let before := x.run tapes tick
  let after := x.step before
  change after.2 = before.2 ∧ after.1.machine = {before.1.machine with pc := before.1.machine.pc + 1} ∧
    after.1.work = before.1.work + 1 ∧
    (∀ j o, after.1.outputs[j]? = some o →
      expanderPublishedFrame x.budget x.n x.m j firstWork x.eps x.phi x.rho x.eta o) ∧
    after.1.outputs.head?.map Snapshot.work = some firstWork ∧ after.1.history.2.2 = before.1.history.2.2 ∧
    after.1.outputs = before.1.outputs ++ [⟨before.1.G, readOutput before.1.machine, before.1.work + 1⟩] ∧
    (after.1 ∈ expanderTerminal x.budget x.n x.m x.eps x.phi x.rho x.eta ∨
      ∃ id, after.1.done = false ∧ after.1.message = ([1, id], []) ∧
        deliver x.n x.m 0 true before.1.G ([1, id], []) = some after.1.G ∧ ValidGraph x.n after.1.G ∧
        after.1.G.length + 1 = before.1.G.length ∧ ExpanderInputs x.n x.phi x.rho after.1.G) at h
  have position : after = x.run tapes (tick + 1) := next.symm
  rw [position] at h
  obtain ⟨unread, machine, _, history, first, draws, out, terminal | ⟨id, opened, message, accepted, valid, smaller, inputs⟩⟩ := h
  · exact Or.inl terminal
  · exact Or.inr ⟨id, opened, message, accepted, valid, smaller, inputs, history, first, machine, unread, draws, out⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory VehicleRoutingSurvey.Routing

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

theorem unitEdgeWords_input (G : Graph) (unit : UnweightedInput G) :
    unitEdgeWords (G.flatMap fun e => [e.id,e.u,e.v]) = G := by
  induction G with
  | nil => rfl
  | cons edge rest ih =>
    have head : edge.weight = 1 := unit edge (by simp)
    have tail : UnweightedInput rest := fun v hv => unit v (List.mem_cons_of_mem _ hv)
    cases edge with
    | mk id u v w =>
      change w = 1 at head
      simp [unitEdgeWords,ih tail,head]

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPhaseRestartFailure_good {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (entry callback resume K : ℕ) (eps eta confidence : ℝ) (G birth : Graph) (S : Strategy)
    (slot : Fin (slots + 1)) (tapes : Fin (slots + 1) → BucketTape)
    (hBirth : expanderBirthData P n m T entry eps G S slot tapes =
      (true, initialNatInput n birth.length birth))
    (hValid : ValidGraph n birth) (hUnit : UnweightedInput birth)
    (hClean : tapes ∉ expanderPhaseRestartFailure P n m T entry callback resume K eps eta confidence G S slot) :
    let bits := capacityBits (max 2 m)
    let strength := K * bits ^ 2
    let bounds := sampledTransferBounds strength ((bits : ℝ) * confidence)
    let response := expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot
    Successful (sampledRefreshProgram strength) bounds n birth.length 0 birth.length eta birth true response
      (fun live output => opNorm (laplacian n output - laplacian n live) ≤ eta * initialMaxDegree n birth)
      (tapes slot) ∧
    (n < birth.length ∧ budgetSamplingRate strength birth.length eta (initialMaxDegree n birth) ≠ 1 →
      ExpanderSamplerScans (sampledRefreshProgram strength) n birth.length birth.length eta birth
        response (tapes slot)) := by
  let words := initialNatInput n birth.length birth
  let response := expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot
  have hLabels : words.headD 0 = n := rfl
  have hGraph : schedulerBirthGraph words = birth := by
    simp [words, schedulerBirthGraph, initialNatInput, unitEdgeWords_input birth hUnit]
  have hSuccess : expanderBirthRestartSuccess K m confidence eta words response (tapes slot) := by
    by_contra hFailure
    apply hClean
    change (expanderBirthData P n m T entry eps G S slot tapes).1 = true ∧
      ValidGraph ((expanderBirthData P n m T entry eps G S slot tapes).2.headD 0)
        (schedulerBirthGraph (expanderBirthData P n m T entry eps G S slot tapes).2) ∧
      ¬ expanderBirthRestartSuccess K m confidence eta (expanderBirthData P n m T entry eps G S slot tapes).2
        response (tapes slot)
    rw [hBirth]
    exact ⟨rfl, by change ValidGraph (words.headD 0) (schedulerBirthGraph words); rwa [hLabels, hGraph], hFailure⟩
  unfold expanderBirthRestartSuccess sampledBirthSuccess at hSuccess
  dsimp only at hSuccess
  rw [hGraph] at hSuccess
  exact hSuccess

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem done_step_adds_output (P : OnlineProgram) (n m T : ℕ) (eta : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPending : s.done = false) (hFinish : (onlineStep P n m 0 T eta G true S tape s).done = true) :
    s.outputs.length < (onlineStep P n m 0 T eta G true S tape s).outputs.length := by
  by_cases stopped : s.machine.halted = true
  · simp [onlineStep, hPending, stopped] at hFinish
  have hLive : s.machine.halted = false := Bool.eq_false_iff.mpr stopped
  cases hCode : P[s.machine.pc]? with
  | none => simp [onlineStep, hPending, hLive, hCode] at hFinish
  | some op =>
      by_cases yield : op = .yield
      · subst op
        rw [onlineStep_yield_outputs P n m 0 T eta G true S tape s hPending hLive hCode]
        simp
      · have eq := onlineStep_nonYield_done P n m 0 T eta G true S tape s hCode yield
        rw [eq, hPending] at hFinish
        contradiction

/-- Only a public yield can change the live graph. A passage between
outputs therefore preserves the graph on which the child is working. -/
theorem expanderGraph_of_sameOutputCount (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (birth : Graph) (S : Strategy) (tape : BucketTape) (start : InteractionState) (ticks : ℕ) :
    let step := onlineStep P n m 0 T eta birth true S tape
    ((step^[ticks]) start).outputs.length = start.outputs.length →
      ((step^[ticks]) start).G = start.G := by
  let step := onlineStep P n m 0 T eta birth true S tape
  have monotone (i : ℕ) : start.outputs.length ≤ ((step^[i]) start).outputs.length := by
    induction i with
    | zero => rfl
    | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (onlineStep_outputs_prefix P n m 0 T eta birth true S tape _).length_le
  change ((step^[ticks]) start).outputs.length = _ → ((step^[ticks]) start).G = _
  induction ticks with
  | zero => intro _; rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro count
      let u := (step^[i]) start
      have noGrowth : (step u).outputs.length = u.outputs.length := by
        have oneStep := (onlineStep_outputs_prefix P n m 0 T eta birth true S tape u).length_le
        change (step u).outputs.length = start.outputs.length at count
        apply Nat.le_antisymm
        · rw [count]; exact monotone i
        · exact oneStep
      have beforeCount : u.outputs.length = start.outputs.length := noGrowth.symm.trans count
      suffices (step u).G = u.G from this.trans (ih beforeCount)
      by_cases inactive : u.done = true ∨ u.machine.halted = true
      · simp [step, onlineStep, inactive]
      have hDone : u.done = false := Bool.eq_false_iff.mpr (not_or.mp inactive).1
      have hLive : u.machine.halted = false := Bool.eq_false_iff.mpr (not_or.mp inactive).2
      cases fetch : P[u.machine.pc]? with
      | none => simp [step, onlineStep, inactive, fetch]
      | some op =>
          by_cases isYield : op = .yield
          · subst op
            have added := onlineStep_yield_outputs P n m 0 T eta birth true S tape u hDone hLive fetch
            change (step u).outputs = _ at added
            rw [added, List.length_append, List.length_singleton] at noGrowth
            omega
          · exact (onlineStep_nonYield_fields P n m 0 T eta birth true S tape u hDone hLive fetch isYield).1

/-- A standalone child that eventually stops has a further output
from each prefix at which it is still running. -/
theorem expanderNextChildOutput_of_done {P : OnlineProgram}
    {n m T : ℕ} {eta : ℝ} {G : Graph} {S : Strategy} {tape : BucketTape}
    (start stop : ℕ) (hStop : (interaction P n m 0 T eta G true S tape stop).done = true)
    (hPending : (interaction P n m 0 T eta G true S tape start).done = false) :
    ∃ ticks,
      let s := interaction P n m 0 T eta G true S tape start
      s.outputs.length < ((onlineStep P n m 0 T eta G true S tape)^[ticks] s).outputs.length := by
  let step := onlineStep P n m 0 T eta G true S tape
  let s := interaction P n m 0 T eta G true S tape start
  have time : start ≤ stop := by
    by_contra bad
    have frozen := interaction_after_inactive P n m 0 T eta G true S tape
      (Nat.le_of_lt (Nat.lt_of_not_ge bad)) (Or.inl hStop)
    have eq := congrArg InteractionState.done frozen
    rw [hPending, hStop] at eq
    contradiction
  let span := stop - start
  have hEnd : (step^[span] s).done = true := by
    have hSum : span + start = stop := Nat.sub_add_cancel time
    rw [show (step^[span] s) = interaction P n m 0 T eta G true S tape stop by
      dsimp only [s, interaction, step]
      rw [← Function.iterate_add_apply, hSum]]
    exact hStop
  have finish (k : ℕ) (hk : (step^[k] s).done = true) : s.outputs.length < (step^[k] s).outputs.length := by
    induction k with
    | zero => exact False.elim (Bool.noConfusion (hPending.symm.trans hk))
    | succ k ih =>
        let u := step^[k] s
        have hNext : (step u).done = true := by rwa [Function.iterate_succ_apply'] at hk
        have first : s.outputs.length ≤ u.outputs.length := by
          have hPrefix := interaction_outputs_prefix P n m 0 T eta G true S tape
            (show start ≤ k + start by omega)
          have eq : interaction P n m 0 T eta G true S tape (k+start) = u := by
            simp only [interaction, Function.iterate_add_apply, step, u, s]
          rw [eq] at hPrefix
          exact hPrefix.length_le
        rw [Function.iterate_succ_apply']
        cases hDone : u.done
        · exact first.trans_lt (done_step_adds_output P n m T eta G S tape u hDone hNext)
        · exact (ih hDone).trans_le (onlineStep_outputs_prefix P n m 0 T eta G true S tape u).length_le
  exact ⟨span, finish span hEnd⟩

theorem expanderNextChildOutput {P : OnlineProgram} {B : ResourceBounds}
    {n m T : ℕ} {eta : ℝ} {G : Graph} {S : Strategy} {tape : BucketTape}
    {Q : Graph → Graph → Prop}
    (hSuccess : Successful P B n m 0 T eta G true S Q tape) (start : ℕ)
    (hPending : (interaction P n m 0 T eta G true S tape start).done = false) :
    ∃ ticks,
      let s := interaction P n m 0 T eta G true S tape start
      s.outputs.length < ((onlineStep P n m 0 T eta G true S tape)^[ticks] s).outputs.length := by
  obtain ⟨stop, hStop, _, _, _, _, _⟩ := hSuccess
  exact expanderNextChildOutput_of_done start stop hStop hPending

/-- The compiled coefficient registers do not change the child's graph,
history or output sequence. Reuse the next-output witness from its
audited standalone execution. -/
theorem expanderConfiguredChildNext {B : ResourceBounds} {K n m T : ℕ} {eta : ℝ}
    {G : Graph} {S : Strategy} {tape : BucketTape} {Q : Graph → Graph → Prop}
    (hSuccess : Successful (sampledRefreshProgram K) B n m 0 T eta G true S Q tape) (start : ℕ)
    (hPending : (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape start).done = false) :
    let supply := supplyRealParameter 2000 (10000 * K : ℕ) ∘ supplyRealParameter 2001 0
    let s := supply (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape start)
    ∃ ticks, s.outputs.length <
      ((onlineStep (configurableAdditiveProgram 2000 2001) n m 0 T eta G true S tape)^[ticks] s).outputs.length := by
  obtain ⟨ticks, hMore⟩ := expanderNextChildOutput hSuccess start hPending
  let raw := interaction (sampledRefreshProgram K) n m 0 T eta G true S tape start
  let supply := supplyRealParameter 2000 (10000 * K : ℕ) ∘ supplyRealParameter 2001 0
  refine ⟨ticks, ?_⟩
  change (supply raw).outputs.length <
    ((onlineStep (configurableAdditiveProgram 2000 2001) n m 0 T eta G true S tape)^[ticks]
      (supply raw)).outputs.length
  rw [configurableAdditive_run K n m 0 T eta G true S tape raw ticks]
  exact hMore

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Run a private activation with the verified context compiler. Its
intermediate PCs stay inside the child block. A callback outside that
block is reached only at the end of the activation. -/
theorem expanderBoundedActivation (slots : ℕ) (leading trailing child : OnlineProgram)
    (coord n m T cn cm cT : ℕ) (eps eta : ℝ) (G birth : Graph)
    (S childS : Strategy) (s ch : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (childTape : BucketTape)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm eta birth ch.message)
    (fits : s.machine.nr 1 < 2 ^ s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (tape : tapes (schedulerActiveSlot slots s) = fun i => childTape (ch.history.2.2.length + i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm 0 cT eta birth true childS childTape)^[i] ch).outputs.length) :
    ∃ k ticks, ticks ≤ k * (4 * s.machine.nr 2 + 18) + 2 ∧ ∃ stores,
      let v := (onlineStep child cn cm 0 cT eta birth true childS childTape)^[k] ch
      let paused := pausedYield child cn cm 0 cT eta birth true childTape v
      let P := compiledSchedulerChild leading coord child trailing
      let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun u => popActivationTape (schedulerActiveSlot slots u))
      let t := ((routed^[ticks]) (s, tapes)).1
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc + 1) ∧
      t.work = s.work + ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧
      activeChildState t.machine (v.machine.pc + 1) = paused.machine ∧
      ChildRunFrame s.machine t.machine ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ v.G = ch.G ∧ v.work = ch.work + k ∧
      t.done = false ∧ t.machine.halted = false ∧
      ((routed^[ticks]) (s, tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => childTape (v.history.2.2.length + i)) ∧
      (∀ j < ticks, let atTick := ((routed^[j]) (s, tapes)).1.machine.pc
        leading.length ≤ atTick ∧ atTick < schedulerChildEntry leading.length child child.length + 1) ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      ∀ j < ticks, let u := ((routed^[j]) (s, tapes)).1
        u ∈ schedulerDrawStates P → schedulerActiveSlot slots u = schedulerActiveSlot slots s := by
  let pad : OnlineProgram := List.replicate leading.length (.core .halt)
  have padLength : pad.length = leading.length := List.length_replicate
  let body := blocks (schedulerChildEntry leading.length child) coord 0 child ++ [.core .halt]
  let short := pad ++ body
  let long := leading ++ body ++ trailing
  let routed (P : OnlineProgram) :=
    optionalSchedulerDraw (schedulerDrawStates P) (fun u x => onlineStep P n m 0 T eps G true S (fun _ => x) u)
      (fun u => popActivationTape (schedulerActiveSlot slots u))
  have shortCode : compiledSchedulerChild pad coord child [] = short := by
    simp only [short, body, compiledSchedulerChild, padLength, List.append_nil, List.append_assoc]
  have longCode : compiledSchedulerChild leading coord child trailing = long := by
    simp only [long, body, compiledSchedulerChild, List.append_assoc]
  have endAddr : leading.length + body.length = schedulerChildEntry leading.length child child.length + 1 := by
    have len := expanderCompiledChild_length leading [] child coord
    have headCode : compiledSchedulerChild leading coord child [] = leading ++ body := by
      simp only [body, compiledSchedulerChild, List.append_nil, List.append_assoc]
    rw [headCode, List.length_append, Nat.add_zero] at len
    exact len
  have shortPC : s.machine.pc = schedulerChildEntry pad.length child ch.machine.pc := by rwa [padLength]
  obtain ⟨k, ticks, cost, stores, hRun⟩ := expander_routed_activation slots pad [] child coord n m T
    cn cm cT eps eta G birth true true S childS s ch tapes childTape shortPC machine inputs fits log running tape more
  dsimp only at hRun
  rw [shortCode, padLength] at hRun
  obtain ⟨atPC, saved, work, outs, graph, _, _, _, _, view, frame, segment, trace, count,
    openChild, liveChild, fetched, childOut, childWork, openOuter, liveOuter, tapeAfter, draws, owned⟩ := hRun
  have ⟨same, interior⟩ := expanderRouted_interval leading body trailing slots n m T ticks eps G true S
    (s, tapes) openOuter liveOuter
  let step := onlineStep child cn cm 0 cT eta birth true childS childTape
  have childGraph := expanderGraph_of_sameOutputCount child cn cm cT eta birth childS childTape ch k
    (congrArg List.length childOut)
  refine ⟨k, ticks, cost, stores, ?_⟩
  dsimp only
  rw [longCode]
  change let t := ((routed long)^[ticks] (s, tapes)).1
    t.machine.pc = coord ∧ _
  have passage (i : ℕ) (hi : i ≤ ticks) : (routed long)^[i] (s, tapes) = (routed short)^[i] (s, tapes) :=
    same i hi
  rw [passage ticks le_rfl]
  refine ⟨atPC, saved, work, outs, graph, view, frame, segment, trace, count, openChild,
    liveChild, fetched, childOut, childGraph, childWork, openOuter, liveOuter, tapeAfter, ?_, draws, ?_⟩
  · intro j hj
    rw [passage j hj.le, ← endAddr]
    exact interior j hj
  · intro j hj
    rw [passage j hj.le]
    let u := ((routed short)^[j] (s, tapes)).1
    obtain ⟨lo, hi⟩ := interior j hj
    change leading.length ≤ u.machine.pc at lo
    change u.machine.pc < leading.length + body.length at hi
    have hFetch : long[u.machine.pc]? = short[u.machine.pc]? := by
      change ((leading ++ body) ++ trailing)[u.machine.pc]? = (pad ++ body)[u.machine.pc]?
      calc
        _ = (leading ++ body)[u.machine.pc]? :=
          List.getElem?_append_left (by simpa only [List.length_append] using hi)
        _ = body[u.machine.pc - leading.length]? := List.getElem?_append_right lo
        _ = (pad ++ body)[u.machine.pc]? := by
          have h : pad.length ≤ u.machine.pc := by rwa [padLength]
          exact (by simpa only [padLength] using
            (List.getElem?_append_right (l₁ := pad) (l₂ := body) h).symm)
    intro hDraw
    change u ∈ schedulerDrawStates long at hDraw
    apply owned j hj
    change u ∈ schedulerDrawStates short
    simpa only [schedulerDrawStates, Set.mem_setOf_eq, ← hFetch] using hDraw

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Suspending a child's yield changes its program counter, but leaves
its output memory available to the coordinator's store-log replay. -/
theorem expanderPrivateCheckpoint_memory (P : OnlineProgram) (n m b T : ℕ)
    (eta : ℝ) (G : Graph) (dec : Bool) (tape : BucketTape) (v : InteractionState)
    (hDone : v.done = false) (hLive : v.machine.halted = false)
    (hYield : P[v.machine.pc]? = some .yield) :
    (pausedYield P n m b T eta G dec tape v).machine =
      {v.machine with pc := v.machine.pc + 1} := by
  simp [pausedYield, onlineStep, hDone, hLive, hYield, deliver_empty_message]

theorem expanderCheckpointView_replay (P : OnlineProgram) (n m b T : ℕ)
    (eta : ℝ) (G : Graph) (dec : Bool) (tape : BucketTape) (v : InteractionState)
    (s before : ArithmeticState) (log : List (Bool × ℕ))
    (hDone : v.done = false) (hLive : v.machine.halted = false)
    (hYield : P[v.machine.pc]? = some .yield)
    (hView : activeChildState s (v.machine.pc + 1) = (pausedYield P n m b T eta G dec tape v).machine)
    (hTrace : ChildStoreTrace before log v.machine) :
    ChildStoreTrace before log (activeChildState s (v.machine.pc + 1)) ∧
      readOutput (activeChildState s (v.machine.pc + 1)) = readOutput v.machine := by
  rw [hView, expanderPrivateCheckpoint_memory P n m b T eta G dec tape v hDone hLive hYield]
  refine ⟨?_, rfl⟩
  let q := {v.machine with pc := v.machine.pc + 1}
  have hTail : ChildStoreTrace v.machine [] q :=
    .noStore (s := v.machine) (u := q) rfl rfl (.nil q)
  simpa only [List.append_nil] using hTrace.append hTail

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A deletion is decoded the same way in the outer game and the
current child. Insertion capacity is irrelevant to this message. -/
theorem expanderDelete_to_child (n m cap id : ℕ) (old live : Graph)
    (hDel : deliver n m 0 true old ([1, id], []) = some live) :
    deliver n cap 0 true old ([1, id], []) = some live := by
  simpa only [deliver] using hDel

/-- Once the induced strategy agrees with the delivered deletion,
the physical resume and the standalone child take the same update. -/
theorem expanderCoordinator_continueChild (D q K n m T slots cT : ℕ) (eps eta : ℝ)
    (G birth : Graph) (S childS : Strategy) (child : OnlineProgram) (entry : ℕ)
    (v outer : InteractionState) (tapes : Fin (slots + 1) → BucketTape) (tape : BucketTape)
    (id : ℕ) (prior : EncodedUpdate)
    (hPC : outer.machine.pc = (expanderCoordinatorAddresses D q K).publication + 1)
    (hLive : outer.machine.halted = false) (hDone : outer.done = false)
    (hMessage : outer.message = ([1, id], []))
    (hSlot : 0 < outer.machine.nr 1)
    (hInput : ChildInputArrays outer.machine n birth.length eta birth prior)
    (hSep : outer.machine.nr 17 + outer.machine.nr 21 ≤ outer.machine.nr 19)
    (hRoom : outer.machine.nr 19 + 2 ≤ outer.machine.nr 56)
    (vDone : v.done = false) (vLive : v.machine.halted = false)
    (vYield : child[v.machine.pc]? = some .yield) (vMore : v.outputs.length < cT)
    (hDeletion : deliver n m 0 true v.G ([1, id], []) = some outer.G)
    (hResponse : childS (pausedYield child n birth.length 0 cT eta birth true tape v).history =
      ([1, id], []))
    (hSaved : outer.machine.nr 54 = schedulerChildEntry entry child (v.machine.pc + 1))
    (hMember : outer.machine.nr 54 ∈ expanderCoordinatorTargets D q K)
    (hView : activeChildState outer.machine (v.machine.pc + 1) =
      (pausedYield child n birth.length 0 cT eta birth true tape v).machine) :
    let P := expanderCoordinatorProgram D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let ch := onlineStep child n birth.length 0 cT eta birth true childS tape v
    ∃ ticks ≤ 1 + ((8 * outer.machine.nr 2 + 25) + 8) +
      (2 * (expanderCoordinatorTargets D q K).length + 3),
      let t := ((routed^[ticks]) (outer, tapes)).1
      ((routed^[ticks]) (outer, tapes)).2 = tapes ∧
      t.machine.pc = schedulerChildEntry entry child ch.machine.pc ∧
      t.machine.halted = false ∧
      t = {outer with machine := t.machine, work := outer.work + ticks} ∧
      ch.machine = activeChildState t.machine ch.machine.pc ∧
      ChildInputArrays t.machine n birth.length eta birth ch.message ∧
      ch.done = false ∧ ch.G = outer.G ∧ ch.history.2.2 = v.history.2.2 ∧
      ChildLogConfigured t.machine ∧
      t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 ∧
      t.machine.nr 63 = 1 ∧
      (∀ j ∈ ([1, 2, 17, 18, 19, 20, 21, 22, 56, 57, 60, 61, 62] : List ℕ),
        t.machine.nr j = outer.machine.nr j) ∧
      (∀ j < outer.machine.nr 19, t.machine.nm j = outer.machine.nm j) ∧
      t.machine.rm = outer.machine.rm ∧
      (∀ i ≥ outer.machine.nr 56, t.machine.nm i = outer.machine.nm i) := by
  let P := expanderCoordinatorProgram D q K
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun u => popActivationTape (schedulerActiveSlot slots u))
  let receiveTicks := 1 + ((8 * outer.machine.nr 2 + 25) + 8)
  let start := (outer, tapes)
  let received := (routed^[receiveTicks] start).1
  let paused := pausedYield child n birth.length 0 cT eta birth true tape v
  let ch := onlineStep child n birth.length 0 cT eta birth true childS tape v
  have hPauses := pausedYield_visible_frame (P := child) (n := n) (m := birth.length)
    (b := 0) (T := cT) (ε := eta) (G := birth) (dec := true) (ω := tape) vDone vLive vYield
  obtain ⟨pausedOut, pausedGraph, _, _, pausedDraws⟩ := hPauses
  change paused.outputs = _ at pausedOut
  change paused.G = v.G at pausedGraph
  have inTime : ¬ cT + 1 ≤ paused.outputs.length := by
    rw [pausedOut, List.length_append, List.length_singleton]
    omega
  have childDel : deliver n birth.length 0 true paused.G ([1, id], []) = some outer.G :=
    pausedGraph.symm ▸ expanderDelete_to_child n m birth.length id v.G outer.G hDeletion
  have hChild : ch = {paused with
      G := outer.G
      message := ([1, id], [])
      done := false
      history := (paused.history.1 ++ [1, id], paused.history.2.1 ++ ([] : List ℝ), paused.history.2.2)} := by
    have hStep := onlineStep_eq_resume_pausedYield (P := child) (n := n) (m := birth.length)
      (b := 0) (T := cT) (ε := eta) (G := birth) (dec := true) (S := childS) (ω := tape) vDone vLive vYield
    change resumeYield n birth.length 0 cT true paused (childS paused.history) = ch at hStep
    rw [← hStep, show childS paused.history = ([1, id], []) from hResponse]
    simp only [resumeYield, inTime, if_false, childDel]
  have chPC : ch.machine.pc = v.machine.pc + 1 := by
    rw [hChild]
    exact congrArg (·.pc) (expanderPrivateCheckpoint_memory child n birth.length 0 cT eta birth true tape
      v vDone vLive vYield)
  obtain ⟨sameTape, arrival, receiveLive, receiveState, newArrays, recvLog, saved, recvFlag, _, receiveView,
    zeroLog, recvRegs, recvCells, recvReal, _, recvHigh⟩ :=
    expanderCoordinator_receiveRouted D q K n m T slots eps eta G birth S outer id prior tapes
      hPC hLive hDone hMessage hSlot hInput hSep hRoom
  have receiveDone : received.done = false := (congrArg InteractionState.done receiveState).trans hDone
  have save : received.machine.nr 54 = outer.machine.nr 54 := saved
  obtain ⟨resumeTicks, resumeBound, resumed⟩ :=
    expanderCoordinator_resumeRouted D q K n m T slots (outer.machine.nr 54) eps G S received tapes
      arrival receiveLive receiveDone save hMember
  let t := (routed^[resumeTicks] (received, tapes)).1
  obtain ⟨tapesAgain, tPC, tLive, tState, nm, rm, _, registers, view⟩ := resumed
  have arrays : ChildInputArrays t.machine n birth.length eta birth ([1, id], []) := by
    apply inputArrays_of_same_fields newArrays nm rm
    intro j hj
    exact registers j (by omega)
  have hRoutedReceive : routed^[receiveTicks] start = (received, tapes) :=
    Prod.ext rfl sameTape
  refine ⟨resumeTicks + receiveTicks, by omega, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply, hRoutedReceive]
  refine ⟨tapesAgain, ?_, tLive, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rm.trans recvReal, ?_⟩
  · exact tPC.trans (hSaved.trans (congrArg (schedulerChildEntry entry child) chPC.symm))
  · have hState : t = {received with machine := t.machine, work := received.work + resumeTicks} := tState
    have hRecv : received = {outer with machine := received.machine, work := outer.work + receiveTicks} := receiveState
    have h := congrArg (fun u : InteractionState => {u with machine := t.machine, work := u.work + resumeTicks}) hRecv
    exact hState.trans (by simpa only [Nat.add_assoc, Nat.add_comm receiveTicks resumeTicks] using h)
  · change ch.machine = activeChildState t.machine ch.machine.pc
    rw [chPC, view, receiveView, hView]
    have machine := congrArg InteractionState.machine hChild
    exact machine
  · change ChildInputArrays t.machine n birth.length eta birth ch.message
    rw [hChild]
    exact arrays
  · exact congrArg InteractionState.done hChild
  · have graph := congrArg InteractionState.G hChild
    exact graph
  · exact (congrArg (fun u : InteractionState => u.history.2.2) hChild).trans pausedDraws

  · obtain ⟨idx, cursor⟩ := recvLog.cursor
    refine ⟨?_, ?_, ⟨idx, ?_⟩⟩
    · rw [registers 1 (by decide)]
      exact recvLog.active
    · rw [registers 41 (by decide), registers 2 (by decide)]
      exact recvLog.stride
    · rw [registers 40 (by decide), registers 2 (by decide), registers 56 (by decide)]
      exact cursor
  · rw [registers 40 (by decide), registers 2 (by decide), registers 56 (by decide)]
    exact zeroLog
  · exact (registers 63 (by decide)).trans recvFlag
  · intro j hj
    have ne : j ≠ 55 := by intro same; subst j; simp at hj
    exact (registers j ne).trans (recvRegs j hj)
  · intro j hj
    exact (congrFun nm j).trans (recvCells j hj)
  · intro j hj
    exact (congrFun nm j).trans (recvHigh j hj)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- One continuing-phase passage forwards a deletion, resumes the same
child, and runs to its next private output. The private graph is the
outer graph after the deletion, and the store log starts at record zero. -/
theorem expanderCoordinator_nextPrivate (D q K n m T slots cT : ℕ) (eps eta : ℝ)
    (G birth : Graph) (S childS : Strategy) (leading trailing child : OnlineProgram) (coord : ℕ)
    (v outer : InteractionState) (tapes : Fin (slots + 1) → BucketTape) (tape : BucketTape)
    (id : ℕ) (prior : EncodedUpdate)
    (layout : expanderCoordinatorProgram D q K = compiledSchedulerChild leading coord child trailing)
    (hPC : outer.machine.pc = (expanderCoordinatorAddresses D q K).publication + 1)
    (hLive : outer.machine.halted = false) (hDone : outer.done = false)
    (hMessage : outer.message = ([1, id], []))
    (hSlot : 0 < outer.machine.nr 1)
    (hFit : outer.machine.nr 1 < 2 ^ outer.machine.nr 2)
    (hInput : ChildInputArrays outer.machine n birth.length eta birth prior)
    (hSep : outer.machine.nr 17 + outer.machine.nr 21 ≤ outer.machine.nr 19)
    (hRoom : outer.machine.nr 19 + 2 ≤ outer.machine.nr 56)
    (vDone : v.done = false) (vLive : v.machine.halted = false)
    (vYield : child[v.machine.pc]? = some .yield) (vMore : v.outputs.length < cT)
    (hDeletion : deliver n m 0 true v.G ([1, id], []) = some outer.G)
    (hResponse : childS (pausedYield child n birth.length 0 cT eta birth true tape v).history =
      ([1, id], []))
    (hSaved : outer.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc + 1))
    (hMember : outer.machine.nr 54 ∈ expanderCoordinatorTargets D q K)
    (hView : activeChildState outer.machine (v.machine.pc + 1) =
      (pausedYield child n birth.length 0 cT eta birth true tape v).machine)
    (hUnread : tapes (schedulerActiveSlot slots outer) = fun i => tape (v.history.2.2.length + i))
    (hMore : let step := onlineStep child n birth.length 0 cT eta birth true childS tape
      ∃ i, (step v).outputs.length < ((step^[i]) (step v)).outputs.length) :
    let P := expanderCoordinatorProgram D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let childStep := onlineStep child n birth.length 0 cT eta birth true childS tape
    ∃ (k prefixTicks childTicks : ℕ) (stores : List (Bool × ℕ)),
      let mounted := ((routed^[prefixTicks]) (outer, tapes)).1
      let t := ((routed^[childTicks + prefixTicks]) (outer, tapes)).1
      let localState := (childStep^[k + 1]) v
      let paused := pausedYield child n birth.length 0 cT eta birth true tape localState
      prefixTicks ≤ 1 + ((8 * outer.machine.nr 2 + 25) + 8) +
        (2 * (expanderCoordinatorTargets D q K).length + 3) ∧
      childTicks ≤ k * (4 * outer.machine.nr 2 + 18) + 2 ∧
      mounted.machine.nr 40 = ledgerLogAddress (mounted.machine.nr 2) (mounted.machine.nr 56) 0 ∧
      t.machine.pc = coord ∧
      t.machine.nr 54 = schedulerChildEntry leading.length child (localState.machine.pc + 1) ∧
      t.machine.halted = false ∧ t.done = false ∧ t.G = outer.G ∧ t.outputs = outer.outputs ∧
      localState.G = outer.G ∧ localState.outputs.length = v.outputs.length + 1 ∧
      localState.done = false ∧ localState.machine.halted = false ∧
      child[localState.machine.pc]? = some .yield ∧
      activeChildState t.machine (localState.machine.pc + 1) = paused.machine ∧
      ChildRunFrame mounted.machine t.machine ∧ ChildLogSegment mounted.machine t.machine stores ∧
      ChildStoreTrace (childStep v).machine stores localState.machine ∧ stores.length ≤ k ∧
      t.work = outer.work + (childTicks + prefixTicks) ∧
      localState.work = (childStep v).work + k ∧ ChildLogConfigured mounted.machine ∧
      (∀ i < outer.machine.nr 19, mounted.machine.nm i = outer.machine.nm i) ∧
      mounted.machine.rm = outer.machine.rm ∧
      ((routed^[childTicks + prefixTicks]) (outer, tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots outer)
          (fun i => tape (localState.history.2.2.length + i)) ∧
      (∀ j ∈ ([1, 2, 17, 18, 19, 20, 21, 22, 56, 57, 60, 61, 62] : List ℕ),
        mounted.machine.nr j = outer.machine.nr j) ∧ t.machine.nr 63 = 1 ∧
      ChildInputArrays t.machine n birth.length eta birth (childStep v).message ∧
      mounted.history.2.2 = outer.history.2.2 ∧
      t.history.2.2.length + v.history.2.2.length = outer.history.2.2.length + localState.history.2.2.length ∧
      (∀ i < childTicks, let u := ((routed^[i + prefixTicks]) (outer, tapes)).1
        u ∈ schedulerDrawStates P → schedulerActiveSlot slots u = schedulerActiveSlot slots outer) ∧
      (∀ i ≥ outer.machine.nr 56, mounted.machine.nm i = outer.machine.nm i) := by
  let P := expanderCoordinatorProgram D q K
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun u => popActivationTape (schedulerActiveSlot slots u))
  let childStep := onlineStep child n birth.length 0 cT eta birth true childS tape
  let ch := childStep v
  obtain ⟨prefixTicks, prefixBound, sameTapes, prefixPC, _, prefixState, prefixView, arrays,
    _, graph, draws, log, zeroLog, flag, regs, prefixNat, prefixReal, prefixHigh⟩ :=
    expanderCoordinator_continueChild D q K n m T slots cT eps eta G birth S childS child leading.length
      v outer tapes tape id prior hPC hLive hDone hMessage hSlot hInput hSep hRoom vDone vLive
      vYield vMore hDeletion hResponse hSaved hMember hView
  let p := ((routed^[prefixTicks]) (outer, tapes)).1
  have fit : p.machine.nr 1 < 2 ^ p.machine.nr 2 := by
    rw [show p.machine.nr 1 = outer.machine.nr 1 from regs 1 (by decide),
      show p.machine.nr 2 = outer.machine.nr 2 from regs 2 (by decide)]
    exact hFit
  have prefixDone : p.done = false := (congrArg InteractionState.done prefixState).trans hDone
  have slot : schedulerActiveSlot slots p = schedulerActiveSlot slots outer := by
    unfold schedulerActiveSlot
    rw [show p.machine.nr 1 = outer.machine.nr 1 from regs 1 (by decide)]
  have unread : tapes (schedulerActiveSlot slots p) = fun i => tape (ch.history.2.2.length + i) := by
    rw [slot, show ch.history.2.2 = v.history.2.2 from draws]
    exact hUnread
  obtain ⟨k, childTicks, childBound, stores, hRun⟩ :=
    expanderBoundedActivation slots leading trailing child coord n m T n birth.length cT eps eta
      G birth S childS p ch tapes tape prefixPC prefixView arrays fit log prefixDone unread hMore
  dsimp only at hRun
  rw [← layout] at hRun
  let u := (routed^[childTicks] (p, tapes)).1
  let localState := (childStep^[k]) ch
  obtain ⟨atCoord, saved, work, outs, activeGraph, view, frame, segment, trace, logged,
    doneChild, liveChild, found, localOut, localGraph, localWork, doneOuter, liveOuter, remaining, _, used, owns⟩ := hRun
  have joined : routed^[childTicks + prefixTicks] (outer, tapes) = routed^[childTicks] (p, tapes) := by
    rw [Function.iterate_add_apply, show routed^[prefixTicks] (outer, tapes) = (p, tapes) from
      Prod.ext rfl sameTapes]
  have localNext : (childStep^[k + 1]) v = localState := Function.iterate_add_apply childStep k 1 v
  have localCount : localState.outputs.length = v.outputs.length + 1 := by
    have added := onlineStep_yield_outputs child n birth.length 0 cT eta birth true childS tape v vDone vLive vYield
    change localState.outputs = ch.outputs at localOut
    change ch.outputs = _ at added
    rw [localOut, added, List.length_append, List.length_singleton]
  have hPrefixWork := congrArg InteractionState.work prefixState
  have hPrefixGraph := congrArg InteractionState.G prefixState
  have hPrefixOutputs := congrArg InteractionState.outputs prefixState
  have hPrefixDraws := congrArg (fun s : InteractionState => s.history.2.2) prefixState
  change p.work = outer.work + prefixTicks at hPrefixWork
  refine ⟨k, prefixTicks, childTicks, stores, ?_⟩
  dsimp only
  rw [joined, localNext]
  refine ⟨prefixBound, ?_, zeroLog, atCoord, saved, liveOuter, doneOuter,
    activeGraph.trans hPrefixGraph, outs.trans hPrefixOutputs, localGraph.trans graph, localCount,
    doneChild, liveChild, found, view, frame, segment, trace, logged, ?_, localWork, log,
    prefixNat, prefixReal, ?_, regs, (frame.control 63 (by decide)).trans flag,
    arrays.preserve frame, hPrefixDraws, ?_, ?_, prefixHigh⟩
  · simpa only [show p.machine.nr 2 = outer.machine.nr 2 from regs 2 (by decide)] using childBound
  · change u.work = p.work + childTicks at work
    rw [work, hPrefixWork]
    omega
  · rw [← slot]
    exact remaining
  · change u.history.2.2.length + ch.history.2.2.length = p.history.2.2.length + localState.history.2.2.length at used
    rw [draws, hPrefixDraws] at used
    exact used
  · intro i hi
    change (routed^[i + prefixTicks] (outer, tapes)).1 ∈ schedulerDrawStates P → _
    rw [Function.iterate_add_apply, show routed^[prefixTicks] (outer, tapes) = (p, tapes) from Prod.ext rfl sameTapes]
    intro h
    exact (owns i hi h).trans slot

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPausedHistory (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (tape : BucketTape) (s : InteractionState)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) :
    (pausedYield P n m 0 T eta G true tape s).history = preYieldHistory s := by
  change (onlineStep P n m 0 T eta G true (fun _ => ([], [])) tape s).history = _
  rw [onlineStep_finalYield P n m 0 T eta G true (fun _ => ([], [])) tape s hDone hLive hYield
    (Or.inr (deliver_empty_message n m 0 true s.G))]

/-- The callback ordinal is the number of already completed child
output-and-update pairs plus the yield currently being processed. -/
theorem expanderPausedOrdinal (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (tape : BucketTape) (s : InteractionState)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield)
    (hPrefix : RecordedUpdatePrefix s.outputs.length s.history.1) :
    childYieldCount (pausedYield P n m 0 T eta G true tape s).history = s.outputs.length + 1 := by
  rw [expanderPausedHistory P n m T eta G tape s hDone hLive hYield]
  exact childYieldCount_preYieldHistory hPrefix

theorem expanderChildTranscript_afterDelete (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G next : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState) (id : ℕ)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) (hTime : s.outputs.length < T)
    (hPrefix : RecordedUpdatePrefix s.outputs.length s.history.1)
    (hReply : S (pausedYield P n m 0 T eta G true tape s).history = ([1, id], []))
    (hDelete : deliver n m 0 true s.G ([1, id], []) = some next) :
    let t := onlineStep P n m 0 T eta G true S tape s
    RecordedUpdatePrefix t.outputs.length t.history.1 := by
  rw [expanderPausedHistory P n m T eta G tape s hDone hLive hYield] at hReply
  apply RecordedUpdatePrefix.after_liveYield P n m 0 T eta G true S tape s hPrefix hDone hLive hYield
    (by omega) next
  · rwa [hReply]
  · exact Or.inr ⟨id, congrArg Prod.fst hReply⟩

/-- A child activation ending before its next yield preserves the
natural transcript prefix, including the ordinal of every prior deletion. -/
theorem expanderChildTranscript_between (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState) (ticks : ℕ) :
    let step := onlineStep P n m 0 T eta G true S tape
    let t := step^[ticks] s
    t.outputs.length = s.outputs.length → RecordedUpdatePrefix s.outputs.length s.history.1 →
      RecordedUpdatePrefix t.outputs.length t.history.1 := by
  let step := onlineStep P n m 0 T eta G true S tape
  have counts : Monotone (fun k => ((step^[k]) s).outputs.length) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [Function.iterate_succ_apply']
    exact (onlineStep_outputs_prefix P n m 0 T eta G true S tape _).length_le
  dsimp only
  intro hCount hTranscript
  change ((step^[ticks]) s).outputs.length = _ at hCount
  rw [hCount]
  suffices h : ((step^[ticks]) s).history.1 = s.history.1 by rw [h]; exact hTranscript
  induction ticks with
  | zero => rfl
  | succ k ih =>
      let u := (step^[k]) s
      have same : u.outputs.length = s.outputs.length := by
        have leStart := counts (Nat.zero_le k)
        have leEnd := counts (Nat.le_succ k)
        change s.outputs.length ≤ u.outputs.length at leStart
        change u.outputs.length ≤ ((step^[k + 1]) s).outputs.length at leEnd
        exact le_antisymm (leEnd.trans hCount.le) leStart
      rw [Function.iterate_succ_apply']
      suffices h : (step u).history.1 = u.history.1 from h.trans (ih same)
      by_cases inactive : u.done = true ∨ u.machine.halted = true
      · simp [step, onlineStep, inactive]
      have hDone : u.done = false := Bool.eq_false_iff.mpr (not_or.mp inactive).1
      have hLive : u.machine.halted = false := Bool.eq_false_iff.mpr (not_or.mp inactive).2
      cases fetched : P[u.machine.pc]? with
      | none => simp [step, onlineStep, inactive, fetched]
      | some op =>
          by_cases yield : op = .yield
          · subst op
            have adds := onlineStep_yield_outputs P n m 0 T eta G true S tape u hDone hLive fetched
            change (step u).outputs = _ at adds
            rw [Function.iterate_succ_apply', adds, List.length_append, List.length_singleton] at hCount
            omega
          · exact (onlineStep_nonYield_fields P n m 0 T eta G true S tape u hDone hLive fetched yield).2.2.2.2

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderExact_ignoresCoefficient :
    ∀ op ∈ exactStorageOnlineProgram, 2000 ∉ realOperands op := by
  decide

/-- The first-phase seed is harmless in exact mode. The exact child
does not read or overwrite the sampled child's coefficient register. -/
theorem expanderExact_coefficient_run (n m T : ℕ) (eta coefficient : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (s : InteractionState) (ticks : ℕ) :
    let step := onlineStep exactStorageOnlineProgram n m 0 T eta G true S tape
    step^[ticks] (supplyRealParameter 2000 coefficient s) =
      supplyRealParameter 2000 coefficient (step^[ticks] s) := by
  let step := onlineStep exactStorageOnlineProgram n m 0 T eta G true S tape
  induction ticks with
  | zero => rfl
  | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact onlineStep_unusedRealParameter exactStorageOnlineProgram n m 0 T eta G true S tape
        2000 coefficient _ (fun op hOp => expanderExact_ignoresCoefficient op (List.mem_of_getElem? hOp))

theorem expanderExactChildNext (n m T : ℕ) (eta coefficient : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (hValid : ValidGraph n G) (hUnit : UnweightedInput G)
    (start : ℕ)
    (hPending : (interaction exactStorageOnlineProgram n m 0 T eta G true S tape start).done = false) :
    let s := supplyRealParameter 2000 coefficient
      (interaction exactStorageOnlineProgram n m 0 T eta G true S tape start)
    ∃ ticks, s.outputs.length <
      ((onlineStep exactStorageOnlineProgram n m 0 T eta G true S tape)^[ticks] s).outputs.length := by
  obtain ⟨stop, _, hStop, _, _⟩ := exactStorage_run_terminates n m T eta G S tape hValid hUnit
  obtain ⟨ticks, hNext⟩ := expanderNextChildOutput_of_done start stop hStop hPending
  refine ⟨ticks, ?_⟩
  rw [expanderExact_coefficient_run]
  exact hNext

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

theorem expanderExactCheckpoint (n m T : ℕ) (eta : ℝ) (G : Graph) (S : Strategy)
    (tape : BucketTape) (hValid : ValidGraph n G) (hUnit : UnweightedInput G) (tick : ℕ) :
    let P := exactStorageOnlineProgram
    let run := interaction P n m 0 T eta G true S tape
    let s := run tick
    s.done = false → s.machine.halted = false → P[s.machine.pc]? = some .yield →
      s.G.Sublist G ∧ (readOutput s.machine).Perm s.G ∧
      s.work + 1 = 11 + 22 * G.length + 27 * s.outputs.length := by
  obtain ⟨stop, _, finish, _, frames⟩ := exactStorage_run_terminates n m T eta G S tape hValid hUnit
  exact expanderExactCheckpoint_of_terminal exactStorageOnlineProgram n m T (11 + 22 * G.length)
    eta G S tape tick stop finish frames

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Those phase tapes observed through read counters produce the same
parent state as the routed tape execution used in the probability bound. -/
theorem expanderBirthState_eq_routed {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape) (ticks : ℕ) :
    let advance s x := onlineStep P n m 0 T eps G true S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    (expanderBirthState P n m T eps G S tapes ticks).1 = (routed^[ticks] ({G := G}, tapes)).1 := by
  have h := routedReadRun_tape_view (schedulerDrawStates P)
    (fun s x => onlineStep P n m 0 T eps G true S (fun _ => x) s)
    (schedulerActiveSlot slots) tapes {G := G} (fun _ => 0) ticks
  have hEmpty : unreadActivationTapes tapes (fun _ => 0) = tapes := by
    funext j i
    simp [unreadActivationTapes]
  dsimp only at h
  rw [hEmpty] at h
  exact (congrArg Prod.fst h).symm

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Transcript replay can use a delivery once every earlier compatible
visit is known to expose the same payload. -/
theorem replayedChildResponse_agreesThrough {State Slot : Type*} [DecidableEq Slot]
    (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → BucketTape) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (tick : ℕ)
    (hVisible : ∀ i < available h, tapes slot i = replayTape h i)
    (hArrival : let q := (routedReadStep draw select advance tapes)^[tick] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (hEarlier : ∀ k < tick, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h →
        payload q.1 = payload ((routedReadStep draw select advance tapes)^[tick] start).1) :
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h =
      payload ((routedReadStep draw select advance tapes)^[tick] start).1 := by
  classical
  let real (k : ℕ) := (routedReadStep draw select advance tapes)^[k] start
  let replay := replayedChildState draw select advance tapes start slot
  let matchDelivery (hist : History) k :=
    (replay hist k).1 ∈ arrivals ∧ ordinal (replay hist k).1 = childYieldCount hist ∧
      (replay hist k).2 slot ≤ available hist
  have tapeEq (j : Slot) (i : ℕ) (hBefore : j = slot → i < available h) :
      tapes j i = Function.update tapes slot (replayTape h) j i := by
    by_cases hOwn : j = slot
    · subst j
      rw [Function.update_self]
      exact hVisible i (hBefore rfl)
    · rw [Function.update_of_ne hOwn]
  have forward (k : ℕ) (cap : (real k).2 slot ≤ available h) : replay h k = real k := by
    apply routedReadRun_visible
    intro j i hi
    exact tapeEq j i (fun same => by subst j; exact hi.trans_le cap)
  have backward (k : ℕ) (cap : (replay h k).2 slot ≤ available h) : real k = replay h k := by
    apply routedReadRun_visible
    intro j i hi
    exact (tapeEq j i (fun same => by subst j; exact hi.trans_le cap)).symm
  have found : matchDelivery h tick := by
    change (replay h tick).1 ∈ arrivals ∧ ordinal (replay h tick).1 = childYieldCount h ∧
      (replay h tick).2 slot ≤ available h
    rw [forward tick hArrival.2.2]
    exact hArrival
  let i := replayIndex matchDelivery h
  have hMatch : matchDelivery h i := replayIndex_spec matchDelivery h ⟨tick, found⟩
  have hLE : i ≤ tick := by
    change Nat.find (replayHit_exists matchDelivery h) ≤ tick
    exact Nat.find_min' _ (Or.inl found)
  have selected : matchDelivery h i := hMatch
  have hReal : real i = replay h i := backward i hMatch.2.2
  change (if matchDelivery h i then payload (replay h i).1 else ([], [])) = payload (real tick).1
  rw [if_pos selected, ← hReal]
  rcases lt_or_eq_of_le hLE with smaller | shared
  · apply hEarlier i smaller
    change (real i).1 ∈ arrivals ∧ ordinal (real i).1 = childYieldCount h ∧ (real i).2 slot ≤ available h
    rw [hReal]
    exact hMatch
  · rw [shared]

/-- The most common instance is the first matching visit to a delivery. -/
theorem replayedChildResponse_first {State Slot : Type*} [DecidableEq Slot]
    (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → BucketTape) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (tick : ℕ)
    (hVisible : ∀ i < available h, tapes slot i = replayTape h i)
    (hArrival : let q := (routedReadStep draw select advance tapes)^[tick] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (hEarlier : ∀ k < tick, let q := (routedReadStep draw select advance tapes)^[k] start
      ¬ (q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)) :
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h =
      payload ((routedReadStep draw select advance tapes)^[tick] start).1 := by
  apply replayedChildResponse_agreesThrough draw arrivals select advance tapes start slot available ordinal payload
    h tick hVisible hArrival
  intro k small
  dsimp only
  intro earlier
  exact False.elim (hEarlier k small earlier)

theorem expanderDeliveryTrace_projects {slots : ℕ} (callback : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots + 1) → BucketTape) (tick : ℕ) :
    let trace := expanderDeliveryTrace callback P n m T eps G S tapes tick
    (trace.1.1, trace.2) = expanderBirthState P n m T eps G S tapes tick := by
  classical
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let jump := routedReadStep draw (schedulerActiveSlot slots) advance tapes
  let monitor := routedReadStep (Prod.fst ⁻¹' draw)
    (fun p : SchedulerMonitor slots => schedulerActiveSlot slots p.1)
    (monitorScheduler slots callback callback advance) tapes
  let project (p : SchedulerMonitor slots × (Fin (slots + 1) → ℕ)) := (p.1.1, p.2)
  have step (p : SchedulerMonitor slots × (Fin (slots + 1) → ℕ)) :
      project (monitor p) = jump (project p) := by
    by_cases hDraw : p.1.1 ∈ draw
    · simp [project, monitor, jump, routedReadStep, routedTapeStep, monitorScheduler, hDraw]
    · simp [project, monitor, jump, routedReadStep, monitorScheduler, hDraw]
  let init : SchedulerMonitor slots × (Fin (slots + 1) → ℕ) :=
    (({G := G}, fun _ => 0), fun _ => 0)
  change project (monitor^[tick] init) = jump^[tick] (project init)
  induction tick with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]

theorem expanderInducedStrategy_delivers {slots : ℕ} (callback resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots + 1) → BucketTape) (slot : Fin (slots + 1)) (hist : History) (tick : ℕ)
    (hVisible : ∀ i < hist.2.2.length, tapes slot i = replayTape hist i)
    (hSeen : let state := expanderDeliveryTrace callback P n m T eps G S tapes tick
      state.1 ∈ schedulerDeliveryEvents slots resume slot ∧
        state.1.2 slot = childYieldCount hist ∧ state.2 slot ≤ hist.2.2.length)
    (hEarlier : ∀ j < tick, let state := expanderDeliveryTrace callback P n m T eps G S tapes j
      ¬ (state.1 ∈ schedulerDeliveryEvents slots resume slot ∧
        state.1.2 slot = childYieldCount hist ∧ state.2 slot ≤ hist.2.2.length)) :
    expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot hist =
      schedulerEncodedMessage (expanderDeliveryTrace callback P n m T eps G S tapes tick).1.1 := by
  unfold expanderInducedStrategy
  exact replayedChildResponse_first _ _ _ _ tapes _ slot _ _ _ hist tick hVisible hSeen hEarlier

theorem expanderChildRecordedDraw (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape) (ticks : ℕ) :
    let s := interaction P n m 0 T eta G true S tape ticks
    ∀ j < s.history.2.2.length, s.history.2.2[j]? = some (tape j) := by
  let start : InteractionState := {G := G}
  let step := onlineStep P n m 0 T eta G true S tape
  change ∀ j < ((step^[ticks]) start).history.2.2.length,
    ((step^[ticks]) start).history.2.2[j]? = some (tape j)
  induction ticks with
  | zero => simp [start]
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      let u := (step^[i]) start
      rcases onlineStep_draws P n m 0 T eta G true S tape u with same | appended
      · change (step u).history.2.2 = u.history.2.2 at same
        change ∀ j < (step u).history.2.2.length, (step u).history.2.2[j]? = _
        rw [same]
        exact ih
      · change (step u).history.2.2 = u.history.2.2 ++ [tape u.history.2.2.length] at appended
        change ∀ j < (step u).history.2.2.length, (step u).history.2.2[j]? = _
        rw [appended]
        intro j limit
        by_cases hOld : j < u.history.2.2.length
        · rw [List.getElem?_append_left hOld]
          exact ih j hOld
        · have atEnd : j = u.history.2.2.length := by
            simp only [List.length_append, List.length_singleton] at limit
            omega
          rw [atEnd, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl

theorem expanderChildReplayTape (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape) (ticks : ℕ)
    (h : History)
    (draws : h.2.2 = (interaction P n m 0 T eta G true S tape ticks).history.2.2) :
    ∀ i < h.2.2.length, tape i = replayTape h i := by
  intro i hi
  have bound : i < (interaction P n m 0 T eta G true S tape ticks).history.2.2.length := draws ▸ hi
  have recorded : h.2.2[i]? = some (tape i) := by
    rw [draws]
    exact expanderChildRecordedDraw P n m T eta G S tape ticks i bound
  simp [replayTape, recorded]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The induced strategy's callback ordinal counts actual pauses of its
own slot. A coordinator segment can prove the ordinal by listing its
visits to that address. -/
theorem expanderDeliveryTrace_count {slots : ℕ} (callback : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape)
    (slot : Fin (slots + 1)) (start length : ℕ) :
    let draw := schedulerDrawStates P
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw draw advance (fun u => popActivationTape (schedulerActiveSlot slots u))
    let state i := ((routed^[i]) (({G := G} : InteractionState), tapes)).1
    let hit i := (state i).machine.pc = callback ∧ schedulerActiveSlot slots (state i) = slot
    (expanderDeliveryTrace callback P n m T eps G S tapes (start + length)).1.2 slot =
      (expanderDeliveryTrace callback P n m T eps G S tapes start).1.2 slot +
        ((List.range length).filter fun i => decide (hit (start + i))).length := by
  classical
  let trace := expanderDeliveryTrace callback P n m T eps G S tapes
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let routed := optionalSchedulerDraw draw advance (fun u => popActivationTape (schedulerActiveSlot slots u))
  let state i := ((routed^[i]) (({G := G} : InteractionState), tapes)).1
  let hit i := (state i).machine.pc = callback ∧ schedulerActiveSlot slots (state i) = slot
  have same (i : ℕ) : (trace i).1.1 = state i := by
    have p := congrArg Prod.fst (expanderDeliveryTrace_projects callback P n m T eps G S tapes i)
    exact p.trans (expanderBirthState_eq_routed P n m T eps G S tapes i)
  have nextCount (i : ℕ) : (trace (i + 1)).1.2 slot =
      (trace i).1.2 slot + if hit i then 1 else 0 := by
    let p := trace i
    have next : trace (i + 1) =
        routedReadStep (Prod.fst ⁻¹' draw) (fun p : SchedulerMonitor slots => schedulerActiveSlot slots p.1)
          (monitorScheduler slots callback callback advance) tapes p := by
      simp only [trace, expanderDeliveryTrace, Function.iterate_succ_apply', p, draw, advance]
    have pEq : p.1.1 = state i := same i
    have increments :
        (trace (i + 1)).1.2 slot =
          (if p.1.1.machine.pc = callback then
            Function.update p.1.2 (schedulerActiveSlot slots p.1.1)
              (p.1.2 (schedulerActiveSlot slots p.1.1) + 1) else p.1.2) slot := by
      rw [next]
      by_cases hDraw : p.1.1 ∈ draw <;>
        simp [routedReadStep, routedTapeStep, monitorScheduler, schedulerPauseEvent, draw, hDraw]
    rw [increments]
    change _ = p.1.2 slot + if hit i then 1 else 0
    unfold hit
    rw [← pEq]
    by_cases hPC : p.1.1.machine.pc = callback
    · by_cases hSlot : schedulerActiveSlot slots p.1.1 = slot
      · simp [hPC, hSlot]
      · have reverse : slot ≠ schedulerActiveSlot slots p.1.1 := Ne.symm hSlot
        simp [hPC, hSlot, reverse, Function.update_apply]
    · simp [hPC]
  change (trace (start + length)).1.2 slot =
    (trace start).1.2 slot + ((List.range length).filter fun i => decide (hit (start + i))).length
  induction length with
  | zero => simp
  | succ k ih =>
      have next : (trace (start + (k + 1))).1.2 slot =
          (trace (start + k)).1.2 slot + if hit (start + k) then 1 else 0 :=
        nextCount (start + k)
      rw [next, ih, List.range_succ, List.filter_append, List.length_append]
      by_cases h : hit (start + k) <;> simp [h, Nat.add_assoc]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A callback raises the delivery ordinal for exactly its active slot.
The first resume after it is therefore the first delivery at that ordinal. -/
theorem expanderInducedStrategy_afterCallback {slots : ℕ} (callback resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots + 1) → BucketTape) (slot : Fin (slots + 1)) (h : History)
    (pause tick : ℕ) (hp : pause < tick)
    (hCallback : (expanderDeliveryTrace callback P n m T eps G S tapes pause).1.1.machine.pc = callback)
    (hSlot : schedulerActiveSlot slots (expanderDeliveryTrace callback P n m T eps G S tapes pause).1.1 = slot)
    (hNoResume : ∀ i, pause < i → i < tick →
      (expanderDeliveryTrace callback P n m T eps G S tapes i).1.1.machine.pc ≠ resume)
    (hVisible : ∀ i < h.2.2.length, tapes slot i = replayTape h i)
    (hSeen : let state := expanderDeliveryTrace callback P n m T eps G S tapes tick
      state.1 ∈ schedulerDeliveryEvents slots resume slot ∧
        state.1.2 slot = childYieldCount h ∧ state.2 slot ≤ h.2.2.length) :
    expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot h =
      schedulerEncodedMessage (expanderDeliveryTrace callback P n m T eps G S tapes tick).1.1 := by
  classical
  let trace := expanderDeliveryTrace callback P n m T eps G S tapes
  let count (i : ℕ) := (trace i).1.2 slot
  have monotoneCount : Monotone count := by
    intro a b hab
    have bound := expanderDeliveryTrace_count callback P n m T eps G S tapes slot a (b - a)
    dsimp only at bound
    change count (a + (b - a)) = count a + _ at bound
    rw [Nat.add_sub_of_le hab] at bound
    omega
  have grows : count (pause + 1) = count pause + 1 := by
    have bound := expanderDeliveryTrace_count callback P n m T eps G S tapes slot pause 1
    dsimp only at bound
    have stateEq := congrArg Prod.fst (expanderDeliveryTrace_projects callback P n m T eps G S tapes pause)
    have routedEq := stateEq.trans (expanderBirthState_eq_routed P n m T eps G S tapes pause)
    change count (pause + 1) = count pause + _
    simpa only [List.range_one, List.filter_cons, Nat.add_zero, ← routedEq, hCallback,
      hSlot, and_self, decide_true, List.filter_nil, List.length_singleton, if_true] using bound
  have hOrdinal : count tick = childYieldCount h := hSeen.2.1
  apply expanderInducedStrategy_delivers callback resume P n m T eps G S tapes slot h tick hVisible hSeen
  intro i hi
  dsimp only
  intro earlier
  rcases le_or_gt i pause with before | after
  · have hLe := monotoneCount before
    have hGrow := monotoneCount (show pause + 1 ≤ tick by omega)
    have hEq : count i = childYieldCount h := earlier.2.1
    omega
  · exact hNoResume i after hi earlier.1.2.2.1

/-- At resume dispatch, replay returns the deletion already installed
in the child's physical update arrays. -/
theorem expanderInducedStrategy_afterCallback_delete {slots : ℕ} (callback resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots + 1) → BucketTape) (slot : Fin (slots + 1)) (h : History)
    (pause tick id cn cm : ℕ) (eta : ℝ) (birth : Graph) (hp : pause < tick) :
    let trace := expanderDeliveryTrace callback P n m T eps G S tapes
    (trace pause).1.1.machine.pc = callback →
    schedulerActiveSlot slots (trace pause).1.1 = slot →
    (∀ i, pause < i → i < tick → (trace i).1.1.machine.pc ≠ resume) →
    (∀ i < h.2.2.length, tapes slot i = replayTape h i) →
    (trace tick).1.1.done = false → (trace tick).1.1.machine.halted = false →
    (trace tick).1.1.machine.pc = resume → schedulerActiveSlot slots (trace tick).1.1 = slot →
    (trace tick).1.2 slot = childYieldCount h → (trace tick).2 slot ≤ h.2.2.length →
    ChildInputArrays (trace tick).1.1.machine cn cm eta birth ([1, id], []) →
    expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot h = ([1, id], []) := by
  dsimp only
  intro hCallback hSlot hNoResume hVisible hDone hLive hPC hResumeSlot hOrdinal hRead hArrays
  have response := expanderInducedStrategy_afterCallback callback resume P n m T eps G S tapes
    slot h pause tick hp hCallback hSlot hNoResume hVisible
    ⟨⟨hDone, hLive, hPC, hResumeSlot⟩, hOrdinal, hRead⟩
  exact response.trans (schedulerEncodedMessage_of_arrays hArrays (Or.inl ⟨rfl, rfl⟩))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open Classical in
theorem expanderAdvance_draw_length (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (u : InteractionState) (x : ℝ) :
    (onlineStep P n m 0 T eps G true S (fun _ => x) u).history.2.2.length =
      u.history.2.2.length + if u ∈ schedulerDrawStates P then 1 else 0 := by
  classical
  by_cases done : u.done = true
  · simp [onlineStep, schedulerDrawStates, done]
  have hDone : u.done = false := Bool.eq_false_of_not_eq_true done
  by_cases halted : u.machine.halted = true
  · simp [onlineStep, schedulerDrawStates, hDone, halted]
  have hHalted : u.machine.halted = false := Bool.eq_false_of_not_eq_true halted
  cases fetched : P[u.machine.pc]? with
  | none => simp [onlineStep, schedulerDrawStates, hDone, hHalted, fetched]
  | some op =>
      cases op <;> simp [onlineStep, schedulerDrawStates, hDone, hHalted, fetched]
      split
      · rfl
      · split <;> rfl

/-- If a passage draws from only one slot, its slot counter increases
by exactly the number of draws appended to the public history. -/
theorem expanderReadRun_count {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape)
    (s : InteractionState) (seen : Fin (slots + 1) → ℕ) (slot : Fin (slots + 1)) (ticks : ℕ) :
    let draw := schedulerDrawStates P
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let trace k := (routedReadStep draw (schedulerActiveSlot slots) advance tapes)^[k] (s, seen)
    (∀ k < ticks, (trace k).1 ∈ draw → schedulerActiveSlot slots (trace k).1 = slot) →
    (trace ticks).2 slot + s.history.2.2.length = seen slot + (trace ticks).1.history.2.2.length := by
  classical
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let step := routedReadStep draw (schedulerActiveSlot slots) advance tapes
  let trace k := step^[k] (s, seen)
  change (∀ k < ticks, (trace k).1 ∈ draw → schedulerActiveSlot slots (trace k).1 = slot) → _
  have lengthStep (u : InteractionState) (x : ℝ) :
      (advance u x).history.2.2.length = u.history.2.2.length + if u ∈ draw then 1 else 0 :=
    expanderAdvance_draw_length P n m T eps G S u x
  change _ → (trace ticks).2 slot + s.history.2.2.length = seen slot + (trace ticks).1.history.2.2.length
  induction ticks with
  | zero => intro _; rfl
  | succ k ih =>
      intro own
      have previous := ih (fun i hi => own i (Nat.lt_succ_of_lt hi))
      let p := trace k
      have next : trace (k + 1) = step p := Function.iterate_succ_apply' step k (s, seen)
      rw [next]
      change p.2 slot + s.history.2.2.length = seen slot + p.1.history.2.2.length at previous
      by_cases hDraw : p.1 ∈ draw
      · have active : schedulerActiveSlot slots p.1 = slot := own k (Nat.lt_succ_self k) hDraw
        simp only [step, routedReadStep, routedTapeStep, hDraw, if_true, active, Function.update_self,
          lengthStep]
        omega
      · simp only [step, routedReadStep, hDraw, if_false, lengthStep, Nat.add_zero]
        exact previous

/-- A deterministic coordinator passage leaves every read counter
unchanged, even when it switches the active slot along the way. -/
theorem expanderReadRun_noDraw {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape)
    (s : InteractionState) (seen : Fin (slots + 1) → ℕ) (ticks : ℕ) :
    let draw := schedulerDrawStates P
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let t := (routedReadStep draw (schedulerActiveSlot slots) advance tapes)^[ticks] (s, seen)
    t.1.history.2.2.length = s.history.2.2.length → t.2 = seen := by
  classical
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let step := routedReadStep draw (schedulerActiveSlot slots) advance tapes
  let trace k := step^[k] (s, seen)
  have lengthStep (u : InteractionState) (x : ℝ) :
      (advance u x).history.2.2.length = u.history.2.2.length + if u ∈ draw then 1 else 0 :=
    expanderAdvance_draw_length P n m T eps G S u x
  have next (k : ℕ) : trace (k + 1) = step (trace k) := Function.iterate_succ_apply' step k (s, seen)
  have lengthTrace (k : ℕ) : (trace (k + 1)).1.history.2.2.length =
      (trace k).1.history.2.2.length + if (trace k).1 ∈ draw then 1 else 0 := by
    rw [next]
    by_cases hit : (trace k).1 ∈ draw <;>
      simp only [step, routedReadStep, routedTapeStep, hit, if_true, if_false, lengthStep]
  have mono : Monotone (fun k => (trace k).1.history.2.2.length) := by
    apply monotone_nat_of_le_succ
    intro k
    change (trace k).1.history.2.2.length ≤ (trace (k + 1)).1.history.2.2.length
    rw [lengthTrace]
    exact Nat.le_add_right _ _
  change (trace ticks).1.history.2.2.length = s.history.2.2.length → (trace ticks).2 = seen
  induction ticks with
  | zero => intro _; rfl
  | succ k ih =>
      intro hCount
      have before : s.history.2.2.length ≤ (trace k).1.history.2.2.length := mono (Nat.zero_le k)
      have same : (trace k).1.history.2.2.length = s.history.2.2.length := by
        rw [lengthTrace] at hCount
        omega
      have noHit : (trace k).1 ∉ draw := by
        intro hit
        rw [lengthTrace, same, if_pos hit] at hCount
        omega
      rw [next]
      simpa only [step, routedReadStep, noHit, if_false] using ih same

/-- A slot remains fresh as long as every draw in the executed prefix
selects a different slot. -/
theorem expanderReadRun_preserves_other {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → BucketTape) (start : State × (Slot → ℕ)) (slot : Slot) (ticks : ℕ) :
    let trace k := (routedReadStep draw select advance tapes)^[k] start
    (∀ k < ticks, (trace k).1 ∈ draw → select (trace k).1 ≠ slot) →
    (trace ticks).2 slot = start.2 slot := by
  classical
  let step := routedReadStep draw select advance tapes
  let trace k := step^[k] start
  change (∀ k < ticks, (trace k).1 ∈ draw → select (trace k).1 ≠ slot) → _
  induction ticks with
  | zero => intro _; rfl
  | succ k ih =>
      intro avoids
      have last : trace (k + 1) = step (trace k) := Function.iterate_succ_apply' step k start
      have prev := ih (fun i hi => avoids i (Nat.lt_succ_of_lt hi))
      change (trace (k+1)).2 slot = start.2 slot
      change (trace k).2 slot = start.2 slot at prev
      rw [last]
      by_cases hit : (trace k).1 ∈ draw
      · have other := (avoids k (Nat.lt_succ_self k) hit).symm
        simpa only [step, routedReadStep, routedTapeStep, hit, if_true, Function.update_of_ne other] using prev
      · simpa only [step, routedReadStep, hit, if_false] using prev

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderLoopInput.run_add (x : ExpanderLoopInput) (tapes : x.Tapes) (start duration : ℕ) :
    x.run tapes (start + duration) = (x.step^[duration]) (x.run tapes start) := by
  unfold ExpanderLoopInput.run
  rw [Nat.add_comm start duration, Function.iterate_add_apply]

theorem ExpanderLoopPhase.trace_state {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (tick : ℕ) :
    (p.trace tapes tick).1.1 = (x.run tapes tick).1 := by
  exact (congrArg Prod.fst (expanderDeliveryTrace_projects x.addresses.publication x.program x.n x.m x.T
    x.eps x.graph x.strategy tapes tick)).trans
    (expanderBirthState_eq_routed x.program x.n x.m x.T x.eps x.graph x.strategy tapes tick)

theorem ExpanderLoopPhase.read_owned {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (start finish : ℕ) (hTime : start ≤ finish)
    (owns : ∀ i, start ≤ i → i < finish → (x.run tapes i).1 ∈ schedulerDrawStates x.program →
      schedulerActiveSlot x.slots (x.run tapes i).1 = p.slot) :
    (p.trace tapes finish).2 p.slot + (x.run tapes start).1.history.2.2.length =
      (p.trace tapes start).2 p.slot + (x.run tapes finish).1.history.2.2.length := by
  let read i := expanderBirthState x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  let step := routedReadStep (schedulerDrawStates x.program) (schedulerActiveSlot x.slots)
    (fun u r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) u) tapes
  have project (i : ℕ) : ((p.trace tapes i).1.1, (p.trace tapes i).2) = read i :=
    expanderDeliveryTrace_projects x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have states (i : ℕ) : (read i).1 = (x.run tapes i).1 :=
    expanderBirthState_eq_routed x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have counters (i : ℕ) : (read i).2 = (p.trace tapes i).2 := (congrArg Prod.snd (project i)).symm
  have advance (k : ℕ) : (step^[k]) (read start) = read (start + k) := by
    change (step^[k]) ((step^[start]) _) = (step^[start + k]) _
    rw [Nat.add_comm start k, Function.iterate_add_apply]
  have owned (k : ℕ) (hk : k < finish - start) :
      ((step^[k]) (read start)).1 ∈ schedulerDrawStates x.program →
        schedulerActiveSlot x.slots ((step^[k]) (read start)).1 = p.slot := by
    rw [advance, states]
    exact owns (start + k) (by omega) (by omega)
  have count := expanderReadRun_count x.program x.n x.m x.T x.eps x.graph x.strategy tapes
    (read start).1 (read start).2 p.slot (finish - start) owned
  change (((step^[finish - start]) (read start)).2 p.slot + (read start).1.history.2.2.length =
    (read start).2 p.slot + ((step^[finish - start]) (read start)).1.history.2.2.length) at count
  rw [advance, Nat.add_sub_of_le hTime, states, states, counters, counters] at count
  exact count

theorem ExpanderLoopInput.outputs_mono (x : ExpanderLoopInput) (tapes : x.Tapes) :
    Monotone (fun i => (x.run tapes i).1.outputs.length) := by
  classical
  apply monotone_nat_of_le_succ
  intro k
  change (x.run tapes k).1.outputs.length ≤ (x.run tapes (k + 1)).1.outputs.length
  rw [x.run_add tapes k 1, Function.iterate_one]
  unfold ExpanderLoopInput.step optionalSchedulerDraw
  split <;> apply List.IsPrefix.length_le <;> apply onlineStep_outputs_prefix

theorem ExpanderLoopInput.acceptedYieldWork {x : ExpanderLoopInput} (tapes : x.Tapes) (tick : ℕ)
    (pc : (x.run tapes tick).1.machine.pc = x.addresses.publication)
    (opened : (x.run tapes tick).1.done = false)
    (live : (x.run tapes tick).1.machine.halted = false) :
    (x.run tapes (tick+1)).1.work = (x.run tapes tick).1.work + 1 := by
  obtain ⟨front, tail, index, layout⟩ := expanderCoordinator_publicationLayout x.D x.q x.strength
  have fetch : x.program[(x.run tapes tick).1.machine.pc]? = some .yield := by
    change (expanderCoordinatorProgram x.D x.q x.strength)[(x.run tapes tick).1.machine.pc]? = _
    rw [pc, layout, ← index, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have noDraw : (x.run tapes tick).1 ∉ schedulerDrawStates x.program := by
    simp [schedulerDrawStates, fetch]
  rw [x.run_add tapes tick 1, Function.iterate_one]
  simp only [ExpanderLoopInput.step, optionalSchedulerDraw, if_neg noDraw]
  simp [onlineStep, opened, live, fetch, resumeYield] <;> (repeat' split) <;> rfl

theorem ExpanderLoopInput.noPublicBefore (x : ExpanderLoopInput) (tapes : x.Tapes) (lo hi : ℕ)
    (published : (x.run tapes hi).1.outputs = (x.run tapes lo).1.outputs)
    (opened : (x.run tapes hi).1.done = false) (live : (x.run tapes hi).1.machine.halted = false) :
    ∀ i, lo ≤ i → i < hi → (x.run tapes i).1.machine.pc ≠ x.addresses.publication := by
  classical
  intro i lower upper atPub
  let state := x.run tapes i
  have frozen : state.1.done = true ∨ state.1.machine.halted = true → x.step state = state := by
    intro stopped
    have noDraw : state.1 ∉ schedulerDrawStates x.program := by
      rcases stopped with h | h <;> simp [schedulerDrawStates, h]
    simp [ExpanderLoopInput.step, optionalSchedulerDraw, noDraw, onlineStep, stopped]
  have active : state.1.done = false ∧ state.1.machine.halted = false := by
    by_contra! stopped
    have stopped' : state.1.done = true ∨ state.1.machine.halted = true := by
      cases h : state.1.done <;> cases l : state.1.machine.halted <;> simp_all
    have eq : x.run tapes hi = state := by
      rw [show hi = i + (hi - i) by omega, x.run_add]
      exact Function.iterate_fixed (frozen stopped') _
    rw [← eq] at stopped'
    simp only [opened, live, Bool.false_eq_true, or_self] at stopped'
  obtain ⟨front, tail, hFront, layout⟩ := expanderCoordinator_publicationLayout x.D x.q x.strength
  have fetch : x.program[state.1.machine.pc]? = some .yield := by
    change (expanderCoordinatorProgram x.D x.q x.strength)[state.1.machine.pc]? = _
    change state.1.machine.pc = x.addresses.publication at atPub
    rw [layout, atPub, ← hFront, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have noDraw : state.1 ∉ schedulerDrawStates x.program := by
    simp [schedulerDrawStates, fetch]
  have add : (x.run tapes (i + 1)).1.outputs.length = state.1.outputs.length + 1 := by
    rw [x.run_add tapes i 1, Function.iterate_one]
    change (x.step state).1.outputs.length = state.1.outputs.length + 1
    simp only [ExpanderLoopInput.step, optionalSchedulerDraw, if_neg noDraw]
    rw [onlineStep_yield_outputs _ _ _ _ _ _ _ _ _ _ _ active.1 active.2 fetch,
      List.length_append, List.length_singleton]
  have a := x.outputs_mono tapes lower
  have b := x.outputs_mono tapes (Nat.succ_le_of_lt upper)
  change (x.run tapes (i+1)).1.outputs.length ≤ (x.run tapes hi).1.outputs.length at b
  rw [add, published] at b
  change state.1.outputs.length + 1 ≤ (x.run tapes lo).1.outputs.length at b
  change (x.run tapes lo).1.outputs.length ≤ state.1.outputs.length at a
  omega

/-- A passage with equal draw-history lengths at both endpoints
neither consumes a tape word nor changes a slot's read counter. -/
theorem expanderLoop_noDrawAt {x : ExpanderLoopInput} {tapes : x.Tapes}
    {start finish : ℕ}
    (same : (x.run tapes finish).1.history.2.2.length = (x.run tapes start).1.history.2.2.length) :
    ∀ i, start ≤ i → i < finish → (x.run tapes i).1 ∉ schedulerDrawStates x.program := by
  classical
  have after (i : ℕ) :
      (x.run tapes (i+1)).1.history.2.2.length = (x.run tapes i).1.history.2.2.length +
        (if (x.run tapes i).1 ∈ schedulerDrawStates x.program then 1 else 0) := by
    rw [x.run_add tapes i 1, Function.iterate_one]
    simp only [ExpanderLoopInput.step, optionalSchedulerDraw]
    split
    · rename_i h
      simpa only [if_pos h] using expanderAdvance_draw_length x.program x.n x.m x.T x.eps x.graph x.strategy
        (x.run tapes i).1 (popActivationTape (schedulerActiveSlot x.slots (x.run tapes i).1) (x.run tapes i).2).1
    · rename_i h
      simpa only [if_neg h] using expanderAdvance_draw_length x.program x.n x.m x.T x.eps x.graph x.strategy
        (x.run tapes i).1 0
  have growth : Monotone (fun i => (x.run tapes i).1.history.2.2.length) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [after]
    omega
  intro i lo hi draw
  have le₁ := growth lo
  change (x.run tapes start).1.history.2.2.length ≤ (x.run tapes i).1.history.2.2.length at le₁
  have le₂ := growth (Nat.succ_le_of_lt hi)
  change (x.run tapes (i+1)).1.history.2.2.length ≤ (x.run tapes finish).1.history.2.2.length at le₂
  rw [after, if_pos draw, same] at le₂
  omega

theorem expanderLoop_noDrawInterval {x : ExpanderLoopInput} {tapes : x.Tapes}
    {start finish : ℕ} (time : start ≤ finish)
    (same : (x.run tapes finish).1.history.2.2.length = (x.run tapes start).1.history.2.2.length) :
    (x.run tapes finish).2 = (x.run tapes start).2 := by
  have noDraw := expanderLoop_noDrawAt same
  have unchanged (k : ℕ) (kTime : start+k ≤ finish) : (x.run tapes (start+k)).2 = (x.run tapes start).2 := by
    induction k with
    | zero => rfl
    | succ i ih =>
        rw [show start+(i+1) = (start+i)+1 by omega, x.run_add tapes (start+i) 1, Function.iterate_one]
        simp only [ExpanderLoopInput.step, optionalSchedulerDraw, if_neg (noDraw (start+i) (by omega) (by omega))]
        exact ih (by omega)
  simpa only [Nat.add_sub_of_le time] using unchanged (finish-start) (by omega)

theorem ExpanderLoopPhase.read_preserved {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (start duration : ℕ)
    (hDraws : (x.run tapes (start + duration)).1.history.2.2.length =
        (x.run tapes start).1.history.2.2.length) :
    (p.trace tapes (start + duration)).2 = (p.trace tapes start).2 := by
  let read i := expanderBirthState x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  let step := routedReadStep (schedulerDrawStates x.program) (schedulerActiveSlot x.slots)
    (fun u r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) u) tapes
  have project (i : ℕ) : ((p.trace tapes i).1.1, (p.trace tapes i).2) = read i :=
    expanderDeliveryTrace_projects x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have states (i : ℕ) : (read i).1 = (x.run tapes i).1 :=
    expanderBirthState_eq_routed x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have advance : read (start + duration) = (step^[duration]) (read start) := by
    change (step^[start + duration]) _ = (step^[duration]) ((step^[start]) _)
    rw [Nat.add_comm start duration, Function.iterate_add_apply]
  have unchanged : ((step^[duration]) (read start)).1.history.2.2.length =
      (read start).1.history.2.2.length := by rwa [← advance, states, states]
  have counters := expanderReadRun_noDraw x.program x.n x.m x.T x.eps x.graph x.strategy tapes
    (read start).1 (read start).2 duration unchanged
  change ((step^[duration]) (read start)).2 = (read start).2 at counters
  rw [← advance] at counters
  exact (congrArg Prod.snd (project (start + duration))).trans
    (counters.trans (congrArg Prod.snd (project start)).symm)

theorem ExpanderLoopPhase.callback_count_preserved {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (start duration : ℕ)
    (hRange : ∀ i < duration, (x.run tapes (start + i)).1.machine.pc ≠ x.addresses.publication) :
    (p.trace tapes (start + duration)).1.2 p.slot = (p.trace tapes start).1.2 p.slot := by
  classical
  have counted := expanderDeliveryTrace_count x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy
    tapes p.slot start duration
  dsimp only at counted
  let hit i := (x.run tapes (start + i)).1.machine.pc = x.addresses.publication ∧
    schedulerActiveSlot x.slots (x.run tapes (start + i)).1 = p.slot
  change (p.trace tapes (start + duration)).1.2 p.slot = (p.trace tapes start).1.2 p.slot +
    ((List.range duration).filter fun i => decide (hit i)).length at counted
  have empty : (List.range duration).filter (fun i => decide (hit i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hIndex, hHit⟩ := List.mem_filter.mp hi
    exact hRange i (List.mem_range.mp hIndex) (of_decide_eq_true hHit).1
  simpa only [empty, List.length_nil, Nat.add_zero] using counted

/-- The installed deletion and the reply seen by the virtual child
agree. The receive routine supplies the first resume address after the
callback, and the trace counters recover its exact transcript ordinal. -/
theorem expanderLoop_reply {x : ExpanderLoopInput} {tapes : x.Tapes} {tick firstWork id : ℕ}
    {p : ExpanderLoopPhase x} (ready : ExpanderLoopReady x tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id) :
    p.response tapes (p.paused tapes).history = ([1, id], []) := by
  let outer := (x.run tapes (tick + 1)).1
  let unread := (x.run tapes (tick + 1)).2
  let duration := 1 + ((8 * outer.machine.nr 2 + 25) + 8)
  let arrival := tick + 1 + duration
  let received := (x.run tapes arrival).1
  have pc : outer.machine.pc = x.addresses.publication + 1 := by
    change (x.run tapes (tick + 1)).1.machine.pc = _
    rw [deletion.machine, ready.pc]
  have live : outer.machine.halted = false := by
    change (x.run tapes (tick + 1)).1.machine.halted = false
    rw [deletion.machine]
    exact ready.live
  have slot : outer.machine.nr 1 = p.slot.val := by
    change (x.run tapes (tick + 1)).1.machine.nr 1 = _
    rw [deletion.machine]
    exact ready.slot
  have inputs : ChildInputArrays outer.machine x.n p.birth.length x.eta p.birth p.prior := by
    change ChildInputArrays (x.run tapes (tick + 1)).1.machine _ _ _ _ _
    rw [deletion.machine]
    exact ⟨ready.input.initN, ready.input.initR, ready.input.updateN, ready.input.updateR, ready.input.reserved⟩
  have separated : outer.machine.nr 17 + outer.machine.nr 21 ≤ outer.machine.nr 19 := by
    change (x.run tapes (tick + 1)).1.machine.nr 17 + (x.run tapes (tick + 1)).1.machine.nr 21 ≤ _
    rw [deletion.machine]
    exact ready.inputSep
  have room : outer.machine.nr 19 + 2 ≤ outer.machine.nr 56 := by
    change (x.run tapes (tick + 1)).1.machine.nr 19 + 2 ≤ _
    rw [deletion.machine]
    exact ready.room
  have receive := expanderCoordinator_receiveRouted x.D x.q x.strength x.n x.m x.T x.slots x.eps x.eta
    x.graph p.birth x.strategy outer id p.prior unread pc live deletion.openState deletion.message
    (by rw [slot]; exact ready.activeSlot) inputs separated room
  have arrive : ((optionalSchedulerDraw (schedulerDrawStates x.program)
      (fun s r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) s)
      (fun s => popActivationTape (schedulerActiveSlot x.slots s)))^[1+((8*outer.machine.nr 2+25)+8)])
      (outer, unread) = x.run tapes arrival :=
    (x.run_add tapes (tick + 1) duration).symm
  dsimp only at receive
  rw [arrive] at receive
  obtain ⟨_, atResume, active, state, arrays, _, _, _, _, _, _, regs, _, _, addressRange, _⟩ := receive
  have resumed : received.done = false := (congrArg InteractionState.done state).trans deletion.openState
  have receivedSlot : schedulerActiveSlot x.slots received = p.slot := by
    have s := (regs 1 (by decide)).trans slot
    change received.machine.nr 1 = p.slot.val at s
    unfold schedulerActiveSlot
    rw [s, dif_pos p.slot.isLt]
  have range (i : ℕ) (hi : i < duration) :
      x.addresses.publication ≤ (x.run tapes (tick + 1 + i)).1.machine.pc ∧
        (x.run tapes (tick + 1 + i)).1.machine.pc < x.addresses.resume := by
    rw [x.run_add tapes (tick + 1) i]
    exact addressRange i hi
  have sameOutputs : received.outputs = outer.outputs := by
    have h := congrArg InteractionState.outputs state
    exact h
  have ordinal : (p.trace tapes arrival).1.2 p.slot = childYieldCount (p.paused tapes).history :=
    (p.callback_count_preserved tapes (tick + 1) duration (fun i hi =>
      x.noPublicBefore tapes (tick + 1) arrival sameOutputs resumed active _
        (Nat.le_add_right _ _) (by dsimp only [arrival]; omega))).trans ready.callbackCount
  have countHistory : received.history.2.2.length = (x.run tapes tick).1.history.2.2.length := by
    have h := congrArg (fun z : InteractionState => z.history.2.2.length) state
    exact h.trans (congrArg List.length deletion.draws)
  have readUnchanged : (p.trace tapes arrival).2 = (p.trace tapes tick).2 := by
    have eq : tick + (1 + duration) = arrival := by unfold arrival; omega
    have transfer := p.read_preserved tapes tick (1 + duration) (by simpa only [eq] using countHistory)
    rwa [eq] at transfer
  have readLength : (p.paused tapes).history.2.2 = (p.child tapes).history.2.2 :=
    (pausedYield_visible_frame (P := p.program) (n := x.n) (m := p.birth.length) (b := 0)
      (T := p.birth.length) (ε := x.eta) (G := p.birth) (dec := true) (ω := tapes p.slot)
      ready.childOpen ready.childLive ready.childYield).2.2.2.2
  have reads : (p.trace tapes arrival).2 p.slot ≤ (p.paused tapes).history.2.2.length := by
    rw [readUnchanged, readLength]
    exact (show (p.trace tapes tick).2 p.slot = (p.child tapes).history.2.2.length from ready.readCount).le
  have observations (i : ℕ) :
      (expanderDeliveryTrace x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes i).1.1 =
        (x.run tapes i).1 := p.trace_state tapes i
  unfold ExpanderLoopPhase.response
  apply expanderInducedStrategy_afterCallback_delete x.addresses.publication x.addresses.resume x.program
    x.n x.m x.T x.eps x.graph x.strategy tapes p.slot (p.paused tapes).history
    tick arrival id x.n p.birth.length x.eta p.birth (by dsimp [arrival]; omega)
  · rw [observations]
    exact ready.pc
  · rw [observations]
    unfold schedulerActiveSlot
    rw [ready.slot, dif_pos p.slot.isLt]
  · intro i lower upper
    rw [observations]
    have eq : i = tick + 1 + (i - (tick + 1)) := by omega
    rw [eq]
    exact Nat.ne_of_lt (range _ (by dsimp [arrival] at upper; omega)).2
  · exact ready.readPrefix
  · rw [observations]; exact resumed
  · rw [observations]; exact active
  · rw [observations]; exact atResume
  · rw [observations]; exact receivedSlot
  · exact ordinal
  · exact reads
  · rw [observations]; exact arrays

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A successful child certifies each output of any earlier prefix. This
allows the parent to use a checkpoint before that child's final output. -/
theorem successful_child_prefix {P : OnlineProgram} {B : ResourceBounds}
    {n globalM T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    {accuracy : Graph → Graph → Prop}
    (hs : Successful P B n globalM 0 T η G true S accuracy ω) :
    ∃ (first : Snapshot), (first.work : ℝ) ≤ initBudget B n globalM η ∧
      ∀ (i j : ℕ) (o : Snapshot),
        (interaction P n globalM 0 T η G true S ω i).outputs[j]? = some o →
        ReweightedSubgraph n o.G o.H ∧
        accuracy o.G o.H ∧
        (o.H.length : ℝ) ≤ sizeBudget B n globalM η ∧
        (o.work : ℝ) - first.work ≤ updateBudget B globalM j η := by
  obtain ⟨k, done, first, _, _, hFirst, hFrames⟩ := hs
  refine ⟨first, hFirst, ?_⟩
  intro i j o ho
  rcases le_total i k with hi | hi
  swap
  · rw [interaction_after_inactive P n globalM 0 T η G true S ω hi (Or.inl done)] at ho
    exact hFrames j o ho
  have hPrefix := interaction_outputs_prefix P n globalM 0 T η G true S ω hi
  have hIndex : j < (interaction P n globalM 0 T η G true S ω i).outputs.length :=
    (List.getElem?_eq_some_iff.mp ho).1
  apply hFrames j o
  rw [List.prefix_iff_getElem?.mp hPrefix j hIndex, ← List.getElem?_eq_getElem hIndex]
  exact ho

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderReweighted_length_le {n : ℕ} {G H : Graph} (hSub : ReweightedSubgraph n G H) :
    H.length ≤ G.length := by
  have included : (H.map Edge.id).toFinset ⊆ (G.map Edge.id).toFinset := by
    intro id belongs
    obtain ⟨e, inH, he⟩ := List.mem_map.mp (List.mem_toFinset.mp belongs)
    obtain ⟨_, _, _, _, original, inG, same, _⟩ := hSub.2 e inH
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨original, inG, by first | exact same.trans he | exact same.symm.trans he⟩)
  have count := (Finset.card_le_card included).trans (List.toFinset_card_le (l := G.map Edge.id))
  simpa only [List.toFinset_card_of_nodup hSub.1, List.length_map] using count

/-- Transfer a configurable child's private yield back to its audited
standalone run. This reuses the established prefix accuracy, support,
and resource bounds for that exact snapshot. -/
theorem expanderConfiguredCheckpoint_bounds {B : ResourceBounds} {K n m T : ℕ}
    {eta : ℝ} {G : Graph} {S : Strategy} {tape : BucketTape} {Q : Graph → Graph → Prop}
    (hSuccess : Successful (sampledRefreshProgram K) B n m 0 T eta G true S Q tape)
    (k : ℕ) :
    let initial := supplyRealParameter 2000 (10000 * K : ℕ)
      (supplyRealParameter 2001 0 ({G := G} : InteractionState))
    let P := configurableAdditiveProgram 2000 2001
    let step := onlineStep P n m 0 T eta G true S tape
    let s := (step^[k]) initial
    s.done = false → s.machine.halted = false → P[s.machine.pc]? = some .yield →
    ∃ first : Snapshot, (first.work : ℝ) ≤ initBudget B n m eta ∧
      ReweightedSubgraph n s.G (readOutput s.machine) ∧ Q s.G (readOutput s.machine) ∧
      ((readOutput s.machine).length : ℝ) ≤ sizeBudget B n m eta ∧
      ((s.work + 1 : ℕ) : ℝ) - first.work ≤ updateBudget B m s.outputs.length eta := by
  let plain := sampledRefreshProgram K
  let P := configurableAdditiveProgram 2000 2001
  let ready : InteractionState := {G := G}
  let supply := supplyRealParameter 2000 (10000 * K : ℕ) ∘ supplyRealParameter 2001 0
  let step := onlineStep P n m 0 T eta G true S tape
  let run := interaction plain n m 0 T eta G true S tape
  let s := (step^[k]) (supply ready)
  dsimp only
  intro hDone hLive hYield
  let snapshot : Snapshot := ⟨s.G, readOutput s.machine, s.work + 1⟩
  have emits := onlineStep_yield_outputs P n m 0 T eta G true S tape s hDone hLive hYield
  change (step s).outputs = s.outputs ++ [snapshot] at emits
  have equal : step s = supply (run (k + 1)) := by
    have runEq := configurableAdditive_run K n m 0 T eta G true S tape ready (k + 1)
    change (step^[k + 1]) (supply ready) = supply (run (k + 1)) at runEq
    rw [Function.iterate_succ_apply'] at runEq
    exact runEq
  have actual : (run (k + 1)).outputs = s.outputs ++ [snapshot] := by
    rw [equal] at emits
    exact emits
  have found : (run (k + 1)).outputs[s.outputs.length]? = some snapshot := by
    rw [actual, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨first, hInit, hPrefix⟩ := successful_child_prefix hSuccess
  obtain ⟨hSub, hQ, hSize, hWork⟩ := hPrefix (k + 1) s.outputs.length snapshot found
  exact ⟨first, hInit, hSub, hQ, hSize, hWork⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderLoopPhase.layout {x : ExpanderLoopInput} (p : ExpanderLoopPhase x) :
    ∃ leading trailing, leading.length = p.entry ∧
      x.program = compiledSchedulerChild leading p.callback p.program trailing := by
  cases mode : p.sampled
  · simpa [ExpanderLoopPhase.entry, ExpanderLoopPhase.callback, ExpanderLoopPhase.program, mode] using
      expanderCoordinator_exactLayout x.D x.q x.strength
  · simpa [ExpanderLoopPhase.entry, ExpanderLoopPhase.callback, ExpanderLoopPhase.program, mode] using
      expanderCoordinator_sampledLayout x.D x.q x.strength

theorem ExpanderLoopPhase.success {x : ExpanderLoopInput} {p : ExpanderLoopPhase x}
    {tapes : x.Tapes} {tick firstWork : ℕ} (ready : ExpanderLoopReady x tapes tick firstWork p)
    (clean : x.clean tapes) (sampled : p.sampled = true) :
    Successful (sampledRefreshProgram x.childStrength) x.childBudget x.n p.birth.length 0 p.birth.length
      x.eta p.birth true (p.response tapes)
      (fun live output => opNorm (laplacian x.n output - laplacian x.n live) ≤
        x.eta * initialMaxDegree x.n p.birth) (tapes p.slot) ∧
    (x.n < p.birth.length ∧ budgetSamplingRate x.childStrength p.birth.length x.eta
      (initialMaxDegree x.n p.birth) ≠ 1 →
      ExpanderSamplerScans (sampledRefreshProgram x.childStrength) x.n p.birth.length p.birth.length
        x.eta p.birth (p.response tapes) (tapes p.slot)) := by
  simpa only [ExpanderLoopPhase.response, ExpanderLoopInput.childBudget] using
    expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
      x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph
      p.birth x.strategy p.slot tapes (ready.birthObserved sampled) ready.birthValid ready.birthUnit (clean p.slot)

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

theorem ExpanderLoopPhase.exactRun {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (exactMode : p.sampled = false) (tick : ℕ) :
    ((p.childStep tapes)^[tick]) p.seed = supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
      (interaction exactStorageOnlineProgram x.n p.birth.length 0 p.birth.length
        x.eta p.birth true (p.response tapes) (tapes p.slot) tick) := by
  simpa only [ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, ExpanderLoopPhase.seed,
    exactMode, Bool.false_eq_true, if_false, interaction] using
    expanderExact_coefficient_run x.n p.birth.length p.birth.length x.eta
      ((10000 * x.childStrength : ℕ) : ℝ) p.birth (p.response tapes) (tapes p.slot)
      ({G := p.birth} : InteractionState) tick

theorem expanderLoop_child_hasNext {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork : ℕ} {p : ExpanderLoopPhase x}
    (ready : ExpanderLoopReady x tapes tick firstWork p) (clean : x.clean tapes)
    (alive : (p.childStep tapes (p.child tapes)).done = false) :
    ∃ k, (p.childStep tapes (p.child tapes)).outputs.length <
      ((p.childStep tapes)^[k] (p.childStep tapes (p.child tapes))).outputs.length := by
  let next := p.childStep tapes (p.child tapes)
  have step : ((p.childStep tapes)^[p.childTick + 1]) p.seed = next :=
    Function.iterate_succ_apply' _ _ _
  cases mode : p.sampled
  · have equ := (p.exactRun tapes mode (p.childTick + 1)).symm
    rw [step] at equ
    have pending : (interaction exactStorageOnlineProgram x.n p.birth.length 0 p.birth.length
        x.eta p.birth true (p.response tapes) (tapes p.slot) (p.childTick + 1)).done = false :=
      (congrArg InteractionState.done equ).trans alive
    have more := expanderExactChildNext x.n p.birth.length p.birth.length x.eta
      ((10000 * x.childStrength : ℕ) : ℝ) p.birth (p.response tapes) (tapes p.slot)
      ready.birthValid ready.birthUnit (p.childTick + 1) pending
    dsimp only at more
    rw [equ] at more
    simpa only [next, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using more
  · have equ := (p.sampledRun tapes mode (p.childTick + 1)).symm
    rw [step] at equ
    have pending : (interaction (sampledRefreshProgram x.childStrength) x.n p.birth.length 0 p.birth.length
        x.eta p.birth true (p.response tapes) (tapes p.slot) (p.childTick + 1)).done = false :=
      (congrArg InteractionState.done equ).trans alive
    have more := expanderConfiguredChildNext (ExpanderLoopPhase.success ready clean mode).1
      (p.childTick + 1) pending
    dsimp only [Function.comp_apply] at more
    rw [equ] at more
    simpa only [next, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true] using more

theorem expanderLoop_messageOfSameCount {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (start : InteractionState) (ticks : ℕ)
    (count : ((p.childStep tapes)^[ticks] start).outputs.length = start.outputs.length) :
    ((p.childStep tapes)^[ticks] start).message = start.message := by
  let step := p.childStep tapes
  have mono : Monotone (fun i => (step^[i] start).outputs.length) := by
    apply monotone_nat_of_le_succ
    intro i
    change (step^[i] start).outputs.length ≤ (step^[i+1] start).outputs.length
    rw [Function.iterate_succ_apply']
    exact (onlineStep_outputs_prefix p.program x.n p.birth.length 0 p.birth.length x.eta p.birth true
      (p.response tapes) (tapes p.slot) _).length_le
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let s := step^[k] start
    have lo : start.outputs.length ≤ s.outputs.length := mono (Nat.zero_le k)
    have hi : s.outputs.length ≤ start.outputs.length := by
      have h : s.outputs.length ≤ (step^[k+1] start).outputs.length := mono (Nat.le_succ k)
      exact h.trans count.le
    have prev := ih (Nat.le_antisymm hi lo)
    rw [Function.iterate_succ_apply']
    change (step s).message = start.message
    suffices h : (step s).message = s.message from h.trans prev
    by_cases stopped : s.done = true ∨ s.machine.halted = true
    · simp [step, ExpanderLoopPhase.childStep, onlineStep, stopped]
    have opened := Bool.eq_false_iff.mpr (not_or.mp stopped).1
    have running := Bool.eq_false_iff.mpr (not_or.mp stopped).2
    cases fetch : p.program[s.machine.pc]? with
    | none => simp [step, ExpanderLoopPhase.childStep, onlineStep, stopped, fetch]
    | some op =>
      by_cases yielded : op = .yield
      · subst op
        have added := onlineStep_yield_outputs p.program x.n p.birth.length 0 p.birth.length x.eta
          p.birth true (p.response tapes) (tapes p.slot) s opened running fetch
        change (step s).outputs = _ at added
        rw [Function.iterate_succ_apply'] at count
        change (step s).outputs.length = start.outputs.length at count
        rw [added, List.length_append, List.length_singleton] at count
        omega
      · cases op <;> simp_all [step, ExpanderLoopPhase.childStep, onlineStep]

theorem expanderLoop_activate {x : ExpanderLoopInput} {tapes : x.Tapes} {tick firstWork id : ℕ}
    {p : ExpanderLoopPhase x} (ready : ExpanderLoopReady x tapes tick firstWork p)
    (clean : x.clean tapes) (deletion : ExpanderLoopDeletion x tapes tick firstWork id) :
    ∃ q mountedAt stores, ExpanderLoopActivation x tapes tick id p q mountedAt stores := by
  let outer := (x.run tapes (tick + 1)).1
  let rem := (x.run tapes (tick + 1)).2
  let v := p.child tapes
  let ch := p.childStep tapes v
  obtain ⟨before, after, address, layout⟩ := p.layout
  have reply := expanderLoop_reply ready deletion
  have delivered : deliver x.n x.m 0 true v.G ([1, id], []) = some outer.G := by
    change deliver x.n x.m 0 true (p.child tapes).G ([1, id], []) = _
    rw [ready.childGraph]
    exact deletion.accepted
  have horizon : v.outputs.length < p.birth.length := by
    have length := ready.childDeletions
    have shrank := deletion.size
    rw [← ready.childGraph] at shrank
    change v.outputs.length + v.G.length = p.birth.length at length
    change outer.G.length + 1 = v.G.length at shrank
    omega
  have localDelete := expanderDelete_to_child x.n x.m p.birth.length id v.G outer.G delivered
  have pauseFrame := pausedYield_visible_frame (P := p.program) (n := x.n) (m := p.birth.length)
    (b := 0) (T := p.birth.length) (ε := x.eta) (G := p.birth) (dec := true) (ω := tapes p.slot)
    ready.childOpen ready.childLive ready.childYield
  have pauseSize : (p.paused tapes).outputs.length ≤ p.birth.length := by
    change v.outputs.length < p.birth.length at horizon
    rw [show (p.paused tapes).outputs = _ from pauseFrame.1, List.length_append, List.length_singleton]
    change v.outputs.length + 1 ≤ p.birth.length
    omega
  have pauseDelete : deliver x.n p.birth.length 0 true (p.paused tapes).G ([1, id], []) = some outer.G := by
    rw [show (p.paused tapes).G = v.G from pauseFrame.2.1]
    exact localDelete
  have resumed := onlineStep_eq_resume_pausedYield (P := p.program) (n := x.n) (m := p.birth.length)
    (b := 0) (T := p.birth.length) (ε := x.eta) (G := p.birth) (dec := true) (ω := tapes p.slot)
    (S := p.response tapes) ready.childOpen ready.childLive ready.childYield
  change resumeYield x.n p.birth.length 0 p.birth.length true (p.paused tapes)
    (p.response tapes (p.paused tapes).history) = ch at resumed
  rw [reply] at resumed
  have chDone : ch.done = false := by
    rw [← resumed]
    exact (resumeYield_accepts pauseSize pauseDelete).2.1
  have chTranscript : RecordedUpdatePrefix ch.outputs.length ch.history.1 :=
    expanderChildTranscript_afterDelete p.program x.n p.birth.length p.birth.length x.eta p.birth outer.G
      (p.response tapes) (tapes p.slot) v id ready.childOpen ready.childLive ready.childYield
      horizon ready.transcript reply localDelete
  have more := expanderLoop_child_hasNext ready clean chDone
  have machine : outer.machine = {(x.run tapes tick).1.machine with pc := (x.run tapes tick).1.machine.pc + 1} :=
    deletion.machine
  have regs (j : ℕ) : outer.machine.nr j = (x.run tapes tick).1.machine.nr j := by rw [machine]
  have slotReg : outer.machine.nr 1 = p.slot.val := (regs 1).trans ready.slot
  have activeSlot : schedulerActiveSlot x.slots outer = p.slot := by
    unfold schedulerActiveSlot
    rw [slotReg, dif_pos p.slot.isLt]
  have fit : outer.machine.nr 1 < 2 ^ outer.machine.nr 2 := by
    rw [slotReg, regs, ready.bits]
    exact (Nat.lt_succ_iff.mp p.slot.isLt).trans_lt (capacity_lt_two_pow_bits x.slots)
  obtain ⟨k, receiveTicks, computeTicks, stores, run⟩ :=
    expanderCoordinator_nextPrivate x.D x.q x.strength x.n x.m x.T x.slots p.birth.length
      x.eps x.eta x.graph p.birth x.strategy (p.response tapes) before after p.program p.callback
      v outer rem (tapes p.slot) id p.prior layout
      (by rw [machine, ready.pc]) (by rw [machine]; exact ready.live) deletion.openState deletion.message
      (by rw [slotReg]; exact ready.activeSlot) fit (by rw [machine]; exact inputArrays_of_same_fields ready.input rfl rfl (fun _ _ => rfl))
      (by simpa only [regs] using ready.inputSep) (by rw [regs, regs]; exact ready.room)
      ready.childOpen ready.childLive ready.childYield horizon delivered reply
      (by rw [regs, ready.saved, address]) (by rw [regs]; exact ready.savedMember)
      (by rw [machine]; exact ready.virtual)
      (by rw [activeSlot]; change (x.run tapes (tick + 1)).2 p.slot = _; rw [deletion.unread]; exact ready.unread) more
  let mountedAt := tick + 1 + receiveTicks
  let callbackAt := tick + 1 + (computeTicks + receiveTicks)
  let q := {p with childTick := k + 1 + p.childTick, callbackTick := callbackAt, prior := ([1, id], [])}
  let w := (p.childStep tapes)^[k + 1] v
  have child : q.child tapes = w := by
    change ((p.childStep tapes)^[k + 1 + p.childTick]) p.seed = w
    rw [Function.iterate_add_apply]
    rfl
  have atEnd : (x.step^[computeTicks + receiveTicks]) (outer, rem) = x.run tapes callbackAt :=
    (x.run_add tapes (tick + 1) (computeTicks + receiveTicks)).symm
  have atMount : (x.step^[receiveTicks]) (outer, rem) = x.run tapes mountedAt :=
    (x.run_add tapes (tick + 1) receiveTicks).symm
  dsimp only at run
  unfold ExpanderLoopInput.step at atMount atEnd
  rw [atMount, atEnd] at run
  obtain ⟨recvCost, runCost, zeroLog, pc, saved, live, opened, graph, outputs, wGraph, wOut, wDone, wLive, wYield,
    wView, frame, segment, store, count, work, _, config, nat, real, tailTapes, control, flag,
    input, preDraws, used, owns, high⟩ := run
  have localOutput : w.outputs.length = ch.outputs.length := by
    have h := onlineStep_yield_outputs p.program x.n p.birth.length 0 p.birth.length x.eta p.birth
      true (p.response tapes) (tapes p.slot) v ready.childOpen ready.childLive ready.childYield
    change ch.outputs = _ at h
    rw [h, List.length_append, List.length_singleton]
    exact wOut
  have wTranscript : RecordedUpdatePrefix w.outputs.length w.history.1 := by
    have h := expanderChildTranscript_between p.program x.n p.birth.length p.birth.length x.eta p.birth
      (p.response tapes) (tapes p.slot) ch k
    have joined : (p.childStep tapes)^[k] ch = w := (Function.iterate_add_apply _ k 1 v).symm
    have count' : ((p.childStep tapes)^[k] ch).outputs.length = ch.outputs.length := by rwa [joined]
    have transcript := h count' chTranscript
    change RecordedUpdatePrefix ((p.childStep tapes)^[k] ch).outputs.length ((p.childStep tapes)^[k] ch).history.1 at transcript
    rwa [joined] at transcript
  refine ⟨q, mountedAt, stores, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, by dsimp [mountedAt]; omega, by change tick + 1 + receiveTicks ≤ tick + 1 + (computeTicks + receiveTicks); omega,
    by dsimp [q]; omega, ?_, ?_, ?_, ?_, ?_, ?_, pc, opened, live, graph, outputs, ?_, ?_,
    frame, segment, config, zeroLog, ?_, ?_, ?_, ?_, flag, ?_, ?_, ?_, ?_, preDraws, ?_, ?_, ?_, ?_, ?_⟩
  · rw [child]; exact wOut
  · rw [child]; exact wDone
  · rw [child]; exact wLive
  · rw [child]; exact wYield
  · rw [child]; exact wGraph
  · rw [child]; exact wTranscript
  · rw [child]; change (x.run tapes callbackAt).1.machine.nr 54 = schedulerChildEntry p.entry p.program (w.machine.pc + 1); rw [address] at saved; exact saved
  · change activeChildState (x.run tapes callbackAt).1.machine ((q.child tapes).machine.pc + 1) =
      (pausedYield p.program x.n p.birth.length 0 p.birth.length x.eta p.birth true (tapes p.slot)
        (q.child tapes)).machine
    rw [child]; exact wView
  · rw [child]; exact store
  · intro i hi
    exact (nat i (by rwa [regs 19])).trans (congrFun (congrArg (fun s => s.nm) machine) i)
  · exact real.trans (congrArg (fun s => s.rm) machine)
  · intro j hj
    exact (control j hj).trans (regs j)
  · rw [activeSlot] at tailTapes
    rw [child, ← deletion.unread]
    exact tailTapes
  · change stores.length ≤ k + 1 + p.childTick - (p.childTick + 1)
    omega
  · rw [work]
    change _ = outer.work + (tick + 1 + (computeTicks + receiveTicks) - (tick + 1))
    omega
  · have msg : ch.message = ([1, id], []) := by
      rw [← resumed]
      exact (resumeYield_accepts pauseSize pauseDelete).2.2.1
    change ChildInputArrays (x.run tapes callbackAt).1.machine _ _ _ _ ([1, id], [])
    rwa [← msg]
  · rw [child]
    change (x.run tapes callbackAt).1.history.2.2.length + v.history.2.2.length =
      (x.run tapes mountedAt).1.history.2.2.length + w.history.2.2.length
    rw [preDraws]
    exact used
  · intro i lo hi draw
    let j := i - mountedAt
    have duration : j < computeTicks := by
      change tick + 1 + receiveTicks ≤ i at lo
      change i < tick + 1 + (computeTicks + receiveTicks) at hi
      dsimp only [j, mountedAt]
      omega
    have index : i = tick + 1 + (j + receiveTicks) := by dsimp only [j, mountedAt] at *; omega
    have atI : x.run tapes i = (x.step^[j + receiveTicks]) (outer, rem) := by
      rw [index, x.run_add]
    rw [atI] at draw ⊢
    exact (owns j duration draw).trans activeSlot
  · have bitReg : outer.machine.nr 2 = x.bits := (regs 2).trans ready.bits
    rw [bitReg] at recvCost runCost
    change tick + 1 + (computeTicks + receiveTicks) - (tick + 1) ≤
      1 + ((8 * x.bits + 25) + 8) + (2 * (expanderCoordinatorTargets x.D x.q x.strength).length + 3) +
        (k + 1 + p.childTick - (p.childTick + 1)) * (4 * x.bits + 18) + 2
    rw [show k + 1 + p.childTick - (p.childTick + 1) = k by omega]
    omega

  · intro i hi
    apply (high i ?_).trans
    · exact congrFun (congrArg (fun s => s.nm) machine) i
    · rwa [regs 56]
  · have join : (p.childStep tapes)^[k] ch = w := (Function.iterate_add_apply _ k 1 v).symm
    have same := expanderLoop_messageOfSameCount p tapes ch k (by rwa [join])
    rw [join] at same
    rw [child]
    exact same.trans (by rw [← resumed]; exact (resumeYield_accepts pauseSize pauseDelete).2.2.1)

/-- The output length at the new checkpoint comes from the existing
child guarantee and the one-edge decrease in the accepted graph. -/
theorem expanderLoop_activatedSize {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p) (clean : x.clean tapes)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (activation : ExpanderLoopActivation x tapes tick id p q mounted stores) :
    (readOutput (q.child tapes).machine).length ≤ q.birth.length := by
  let v := q.child tapes
  have hgraph : v.G.length ≤ q.birth.length := by
    change (q.child tapes).G.length ≤ _
    rw [activation.childGraph, activation.birth]
    have balance := ready.childDeletions
    rw [ready.childGraph] at balance
    have shrank := deletion.size
    omega
  cases mode : q.sampled with
  | false =>
      let raw := interaction exactStorageOnlineProgram x.n q.birth.length 0 q.birth.length x.eta q.birth
        true (q.response tapes) (tapes q.slot) q.childTick
      have transport : v = supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ) raw :=
        q.exactRun tapes mode q.childTick
      have opened : raw.done = false :=
        (congrArg InteractionState.done transport).symm.trans activation.childDone
      have alive : raw.machine.halted = false :=
        (congrArg (fun s : InteractionState => s.machine.halted) transport).symm.trans activation.childLive
      have yielded : exactStorageOnlineProgram[raw.machine.pc]? = some .yield :=
        (congrArg (fun s : InteractionState => exactStorageOnlineProgram[s.machine.pc]?) transport).symm.trans
          (by simpa only [ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using activation.childYield)
      have exactOut := (expanderExactCheckpoint x.n q.birth.length q.birth.length x.eta q.birth
        (q.response tapes) (tapes q.slot) (activation.birth.symm ▸ ready.birthValid)
        (activation.birth.symm ▸ ready.birthUnit) q.childTick opened alive yielded).2.1
      exact (show (readOutput v.machine).length = v.G.length by rw [transport]; exact exactOut.length_eq).le.trans hgraph
  | true =>
      have earlierMode : p.sampled = true := activation.mode.symm.trans mode
      have sameResponse : q.response tapes = p.response tapes := by
        unfold ExpanderLoopPhase.response
        rw [activation.slot]
      have earlier := (ExpanderLoopPhase.success ready clean earlierMode).1
      have success : Successful (sampledRefreshProgram x.childStrength) x.childBudget x.n q.birth.length 0
          q.birth.length x.eta q.birth true (q.response tapes)
          (fun live output => opNorm (laplacian x.n output - laplacian x.n live) ≤
            x.eta * initialMaxDegree x.n q.birth) (tapes q.slot) := by
        rw [activation.birth, activation.slot, sameResponse]
        exact earlier
      have seed : supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
          (supplyRealParameter 2001 0 ({G := q.birth} : InteractionState)) = q.seed := by
        congr 1
        simp [supplyRealParameter]
      have checkpoint := expanderConfiguredCheckpoint_bounds success q.childTick
      have result := checkpoint
        (by simpa only [seed, ExpanderLoopPhase.child, ExpanderLoopPhase.childStep,
          ExpanderLoopPhase.program, mode, if_true] using activation.childDone)
        (by simpa only [seed, ExpanderLoopPhase.child, ExpanderLoopPhase.childStep,
          ExpanderLoopPhase.program, mode, if_true] using activation.childLive)
        (by simpa only [seed, ExpanderLoopPhase.child, ExpanderLoopPhase.childStep,
          ExpanderLoopPhase.program, mode, if_true] using activation.childYield)
      obtain ⟨_, _, sub, _, _, _⟩ := result
      have bound := expanderReweighted_length_le sub
      have localSize : (readOutput v.machine).length ≤ v.G.length := by
        simpa only [v, seed, ExpanderLoopPhase.child, ExpanderLoopPhase.childStep,
          ExpanderLoopPhase.program, mode, if_true] using bound
      exact localSize.trans hgraph

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Only the saved continuation and the initial/update flag control the
callback. The clipped sampler keeps serving its exact storage phase. -/
theorem expanderCoordinator_callbackRouted (D q K n m T slots : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).sampledCallback)
    (hLive : s.machine.halted = false) (hDone : s.done = false) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let target := expanderCoordinatorClippedTarget D q K
    let direct := s.machine.nr 54 ≤ target
    let ticks := if direct then 2 else 4
    let destination := if direct ∨ s.machine.nr 63 = 0 then A.replay else A.dispatch
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s, tapes) =
      ({s with
        machine := {s.machine with
          pc := destination
          nr := Function.update s.machine.nr 8 (if direct then target else 0)}
        work := s.work + ticks}, tapes) := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let target := expanderCoordinatorClippedTarget D q K
  let direct := s.machine.nr 54 ≤ target
  let ticks := if direct then 2 else 4
  let destination := if direct ∨ s.machine.nr 63 = 0 then A.replay else A.dispatch
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  let next := onlineStep P n m 0 T eps G true S tape
  obtain ⟨front, rest, hFront, hCode⟩ := expanderCoordinator_callbackLayout D q K
  have fetch (i : ℕ) (hi : i < 4) :
      P[A.sampledCallback + i]? = (expanderCoordinatorCallbackCode D q K)[i]? := by
    have length : (expanderCoordinatorCallbackCode D q K).length = 4 := rfl
    change (expanderCoordinatorProgram D q K)[A.sampledCallback + i]? = _
    change front.length = A.sampledCallback at hFront
    rw [hCode, ← hFront, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
  change s.machine.pc = A.sampledCallback at hPC
  have f0 : P[A.sampledCallback]? = some (.core (.natConst 8 target)) := fetch 0 (by decide)
  have f1 : P[A.sampledCallback + 1]? =
      some (.core (.natBranch 54 8 A.replay (A.sampledCallback + 2))) := fetch 1 (by decide)
  have f2 : P[A.sampledCallback + 2]? = some (.core (.natConst 8 0)) := fetch 2 (by decide)
  have f3 : P[A.sampledCallback + 3]? =
      some (.core (.natBranch 63 8 A.replay A.dispatch)) := fetch 3 (by decide)
  let afterTwo := {s with
    machine := {s.machine with
      pc := if direct then A.replay else A.sampledCallback + 2
      nr := Function.update s.machine.nr 8 target}
    work := s.work + 2}
  have two : next^[2] s = afterTwo := by
    change next (next s) = afterTwo
    simp only [next, onlineStep, hDone, hLive, hPC, f0, f1, Bool.false_eq_true, or_self, if_false,
      onlineCoreCode, arithmeticStep, List.getElem?_map, Option.map_some, Function.update_self,
      Function.update_of_ne (show (54 : ℕ) ≠ 8 by decide), afterTwo, direct, Nat.add_assoc]
  let result := {s with
    machine := {s.machine with pc := destination, nr := Function.update s.machine.nr 8 (if direct then target else 0)}
    work := s.work + ticks}
  have run : next^[ticks] s = result := by
    by_cases hDirect : direct
    · simpa only [ticks, destination, result, hDirect, if_true, true_or, afterTwo] using two
    · change (next^[if direct then 2 else 4]) s = result
      rw [if_neg hDirect, show 4 = 2 + 2 from rfl, Function.iterate_add_apply, two]
      change next (next afterTwo) = result
      simp only [next, onlineStep, hDone, hLive, afterTwo, hDirect, if_false, Bool.false_eq_true,
        or_self, f2, f3, show A.sampledCallback + 2 + 1 = A.sampledCallback + 3 by omega,
        onlineCoreCode, arithmeticStep, List.getElem?_map, Option.map_some, Function.update_self,
        Function.update_idem, Function.update_of_ne (show (63 : ℕ) ≠ 8 by decide), Nat.le_zero,
        result, destination, ticks, false_or, Nat.add_assoc]
  have count : (next^[ticks] s).history.2.2.length = s.history.2.2.length := by
    rw [run]
  have route := expander_routed_no_draw slots P n m T eps G S s tapes ticks count
  dsimp only at route ⊢
  rw [route]
  exact congrArg (fun u => (u, tapes)) run

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderCoordinatorDispatch_correct (s : ArithmeticState) (G G' : Graph)
    (n m id : ℕ) (hPC : s.pc = 0) (hLive : s.halted = false)
    (hValid : ValidGraph n G) (hDelivered : deliver n m 0 true G ([1, id], []) = some G')
    (hCount : s.nr 60 = G.length) (hLabels : s.nr 62 = n) :
    let t := (arithmeticStep expanderCoordinatorDispatchCode)^[
      if s.nr 61 ≤ 2 * G'.length then 4 else 5] s
    t.pc = (if s.nr 61 ≤ 2 * G'.length then 5 else if G'.length ≤ n then 6 else 7) ∧
      t.halted = false ∧ t.nr 60 = G'.length ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.rr = s.rr ∧ (∀ j, j ≠ 60 → j ≠ 9 → j ≠ 8 → t.nr j = s.nr j) ∧
      ValidGraph n G' := by
  have hDelivery : deliverDeletionIDs n m G [id] = some G' := by
    rw [deliverDeletionIDs_singleton, hDelivered]
  obtain ⟨hValid', hLength⟩ := deliverDeletionIDs_length hValid hDelivery
  have hCount' : s.nr 60 - 1 = G'.length := by simp only [List.length_singleton] at hLength; omega
  have hDouble : G'.length + G'.length = 2 * G'.length := by omega
  by_cases hRetain : s.nr 61 ≤ 2 * G'.length <;> by_cases hSparse : G'.length ≤ n <;>
    simp [expanderCoordinatorDispatchCode, arithmeticStep, Function.iterate_succ_apply', hPC, hLive,
      hCount', hDouble, hLabels, hRetain, hSparse, hValid', Function.update_apply] <;>
    (intro j hj h9 h8; simp [hj, h9, h8])

theorem mountedExpanderCoordinatorDispatch_correct (before after : OnlineProgram)
    (n m T : ℕ) (eps : ℝ) (G : Graph) (strategy : Strategy) (tape : ℕ → ℝ)
    (s : InteractionState) (old live : Graph) (id : ℕ)
    (hPC : s.machine.pc = 0) (hActive : s.machine.halted = false) (hDone : s.done = false)
    (hValid : ValidGraph n old) (hDelivery : deliver n m 0 true old ([1, id], []) = some live)
    (hCount : s.machine.nr 60 = old.length) (hLabels : s.machine.nr 62 = n) :
    let P := embedCoreBlock before expanderCoordinatorDispatchCode after
    let mounted := {s with machine := shiftPC before.length s.machine}
    let ticks := if s.machine.nr 61 ≤ 2 * live.length then 4 else 5
    let t := (onlineStep P n m 0 T eps G true strategy tape)^[ticks] mounted
    t.machine.pc = before.length + (if s.machine.nr 61 ≤ 2 * live.length then 5
      else if live.length ≤ n then 6 else 7) ∧
    t = {s with machine := t.machine, work := s.work + ticks} ∧
    t.machine.halted = false ∧ t.machine.nr 60 = live.length ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, j ≠ 60 → j ≠ 9 → j ≠ 8 → t.machine.nr j = s.machine.nr j) ∧ ValidGraph n live := by
  obtain ⟨hExit, hLive, hSize, hNat, hReal, hRR, hFrame, hGraph⟩ :=
    expanderCoordinatorDispatch_correct s.machine old live n m id hPC hActive hValid hDelivery hCount hLabels
  have hMount := embedCoreBlock_liveRun before expanderCoordinatorDispatchCode after n m 0 T eps G true
    strategy tape s (if s.machine.nr 61 ≤ 2 * live.length then 4 else 5) hDone hLive
  dsimp only
  rw [hMount]
  exact ⟨congrArg (before.length + ·) hExit, rfl, hLive, hSize, hNat, hReal, hRR, hFrame, hGraph⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Update the live count after an accepted deletion, then continue to
the output replay or scan the retiring sampled phase. -/
theorem expanderCoordinator_dispatchRouted (D q K n m T slots id : ℕ) (eps : ℝ)
    (G old live : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).dispatch)
    (hActive : s.machine.halted = false) (hDone : s.done = false)
    (hValid : ValidGraph n old) (hDeletion : deliver n m 0 true old ([1, id], []) = some live)
    (hCount : s.machine.nr 60 = old.length) (hLabels : s.machine.nr 62 = n) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let retain := s.machine.nr 61 ≤ 2 * live.length
    let ticks := (if retain then 4 else 5) + 1
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[ticks]) (s, tapes)).1
    ((routed^[ticks]) (s, tapes)).2 = tapes ∧
      t.machine.pc = (if retain then A.replay else A.restartScan) ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      t.machine.halted = false ∧ t.machine.nr 60 = live.length ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
      (∀ j, j ≠ 60 → j ≠ 9 → j ≠ 8 → t.machine.nr j = s.machine.nr j) ∧ ValidGraph n live := by
  let A := expanderCoordinatorAddresses D q K
  let P := expanderCoordinatorProgram D q K
  let retain := s.machine.nr 61 ≤ 2 * live.length
  let spent := if retain then 4 else 5
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  let next := onlineStep P n m 0 T eps G true S tape
  obtain ⟨front, rest, frontLen, code⟩ := expanderCoordinator_dispatchLayout D q K
  let jumps : OnlineProgram :=
    [.core (.jump A.replay), .core (.jump A.restartScan), .core (.jump A.restartScan)]
  change P = embedCoreBlock front expanderCoordinatorDispatchCode (jumps ++ rest) at code
  let raw := {s with machine := {s.machine with pc := 0}}
  have hShift : {raw with machine := shiftPC front.length raw.machine} = s := by
    change front.length = A.dispatch at frontLen
    change s.machine.pc = A.dispatch at hPC
    simp only [raw, shiftPC, Nat.add_zero, frontLen, ← hPC]
  have run := mountedExpanderCoordinatorDispatch_correct front (jumps ++ rest) n m T eps G S tape raw old live id
    rfl hActive hDone hValid hDeletion hCount hLabels
  dsimp only at run
  rw [← code, hShift] at run
  let u := next^[spent] s
  obtain ⟨uPC, uState, uLive, uCount, uNat, uReal, uRR, uRegs, valid⟩ := run
  change u.machine.pc = front.length + (if retain then 5 else if live.length ≤ n then 6 else 7) at uPC
  change u = {s with machine := u.machine, work := s.work + spent} at uState
  have uDone : u.done = false := (congrArg InteractionState.done uState).trans hDone
  let target := if retain then A.replay else A.restartScan
  have fetch : P[u.machine.pc]? = some (.core (.jump target)) := by
    rw [uPC, code]
    let beforeJumps := embedCoreBlock front expanderCoordinatorDispatchCode []
    have len : beforeJumps.length = front.length + 5 := by
      simp [beforeJumps, embedCoreBlock, expanderCoordinatorDispatchCode]
    have split : embedCoreBlock front expanderCoordinatorDispatchCode (jumps ++ rest) =
        beforeJumps ++ (jumps ++ rest) := by simp only [beforeJumps, embedCoreBlock, List.append_nil]
    rw [split]
    by_cases stay : retain
    · rw [if_pos stay, ← len, List.getElem?_append_right le_rfl, Nat.sub_self]
      simp [jumps, target, stay]
    · rw [if_neg stay]
      by_cases small : live.length ≤ n
      · rw [if_pos small, List.getElem?_append_right (by omega),
          show front.length + 6 - beforeJumps.length = 1 by omega]
        simp [jumps, target, stay]
      · rw [if_neg small, List.getElem?_append_right (by omega),
          show front.length + 7 - beforeJumps.length = 2 by omega]
        simp [jumps, target, stay]
  let final : InteractionState := {u with machine := {u.machine with pc := target}, work := u.work + 1}
  have jump : next u = final := by
    have active : u.machine.halted = false := uLive
    simp only [next, onlineStep, uDone, active, Bool.false_eq_true, or_self, if_false,
      fetch, arithmeticStep, List.getElem?_map, Option.map_some, final]
  have endRun : next^[spent + 1] s = final := by
    rw [Function.iterate_succ_apply']
    exact jump
  have count : (next^[spent + 1] s).history.2.2.length = s.history.2.2.length := by
    rw [endRun]
    change u.history.2.2.length = s.history.2.2.length
    have same := congrArg (fun t : InteractionState => t.history.2.2.length) uState
    exact same
  have route := expander_routed_no_draw slots P n m T eps G S s tapes (spent + 1) count
  dsimp only at route ⊢
  rw [route, endRun]
  refine ⟨rfl, rfl, ?_, uLive, uCount, uNat, uReal, uRR, uRegs, valid⟩
  have joined := congrArg (fun t : InteractionState =>
    {t with machine := final.machine, work := t.work + 1}) uState
  simpa only [Nat.add_assoc] using joined

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLoop_dispatch (x : ExpanderLoopInput) (p : ExpanderLoopPhase x)
    (s : InteractionState) (tapes : x.Tapes) (old : Graph) (id : ℕ)
    (hPC : s.machine.pc = p.callback) (hDone : s.done = false) (hLive : s.machine.halted = false)
    (hDelete : deliver x.n x.m 0 true old ([1, id], []) = some s.G) (hValid : ValidGraph x.n old)
    (hFlag : s.machine.nr 63 = 1)
    (hCount : p.sampled = true → expanderCoordinatorClippedTarget x.D x.q x.strength < s.machine.nr 54 →
      s.machine.nr 60 = old.length)
    (hBirth : s.machine.nr 61 = p.birth.length) (hLabels : s.machine.nr 62 = x.n) :
    ∃ ticks ≤ 10, let t := (x.step^[ticks]) (s, tapes)
      t.2 = tapes ∧ ExpanderLoopDecision x s t.1 ticks (p.retires s) := by
  classical
  cases mode : p.sampled with
  | false =>
      refine ⟨0, by decide, rfl, ⟨?_, ?_, rfl, hLive, rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
      · intro _
        change s.machine.pc = x.addresses.replay
        simpa only [ExpanderLoopPhase.callback, mode, Bool.false_eq_true, if_false] using hPC
      · intro h
        simp [ExpanderLoopPhase.retires, mode] at h
      · intros; rfl
      · intros; rfl
      · intro h
        simp [ExpanderLoopPhase.retires, mode] at h
      · intro _ h _
        have addr : x.addresses.replay ≠ x.addresses.sampledCallback := by
          unfold ExpanderLoopInput.addresses expanderCoordinatorAddresses expanderCoordinatorAssembly
          dsimp only
          omega
        have prior : s.machine.pc = x.addresses.replay := by
          simpa [ExpanderLoopPhase.callback, mode] using hPC
        exact (addr (prior.symm.trans h)).elim
  | true =>
      let target := expanderCoordinatorClippedTarget x.D x.q x.strength
      let direct := s.machine.nr 54 ≤ target
      let callbackTicks := if direct then 2 else 4
      let mid := {s with
        machine := {s.machine with
          pc := if direct then x.addresses.replay else x.addresses.dispatch
          nr := Function.update s.machine.nr 8 (if direct then target else 0)}
        work := s.work + callbackTicks}
      have atCallback : s.machine.pc = x.addresses.sampledCallback := by
        simpa only [ExpanderLoopPhase.callback, mode, if_true] using hPC
      have callback := expanderCoordinator_callbackRouted x.D x.q x.strength x.n x.m x.T x.slots
        x.eps x.graph x.strategy s tapes atCallback hLive hDone
      have first : x.step^[callbackTicks] (s, tapes) = (mid, tapes) := by
        simpa only [ExpanderLoopInput.step, mid, callbackTicks, direct, target, hFlag, Nat.one_ne_zero, or_false] using callback
      have mids j (hj : j ≠ 8) : mid.machine.nr j = s.machine.nr j :=
        Function.update_of_ne hj _ _
      have midView pc : activeChildState mid.machine pc = activeChildState s.machine pc := by
        exact expanderActiveChildState_frame pc (mids 1 (by decide)) (mids 2 (by decide))
          (mids 56 (by decide)) rfl (fun j hj => ⟨mids j (by omega), rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
      by_cases short : direct
      · have noRetire : ¬ p.retires s := fun h => (Nat.not_lt_of_ge short) h.2.1
        refine ⟨callbackTicks, by simp [callbackTicks, short], ?_⟩
        rw [first]
        refine ⟨rfl, ⟨?_, fun h => (noRetire h).elim, rfl, hLive, rfl, rfl, ?_, midView,
          fun h => (noRetire h).elim, fun _ _ h => (Nat.not_lt_of_ge short h).elim⟩⟩
        · intro _
          simp [mid, short]
        · intro j h8 _ _
          exact mids j h8
      · let retain := p.birth.length ≤ 2 * s.G.length
        let dispatchTicks := (if retain then 4 else 5) + 1
        have dispatchPC : mid.machine.pc = x.addresses.dispatch := by simp [mid, short]
        have run := expanderCoordinator_dispatchRouted x.D x.q x.strength x.n x.m x.T x.slots id
          x.eps x.graph old s.G x.strategy mid tapes dispatchPC hLive hDone hValid hDelete
          ((mids 60 (by decide)).trans (hCount mode (Nat.lt_of_not_ge short)))
          ((mids 62 (by decide)).trans hLabels)
        let last := (x.step^[dispatchTicks] (mid, tapes)).1
        have birth : mid.machine.nr 61 = p.birth.length := (mids 61 (by decide)).trans hBirth
        change (let d := (if mid.machine.nr 61 ≤ 2 * s.G.length then 4 else 5) + 1
          let t := x.step^[d] (mid, tapes)
          t.2 = tapes ∧ t.1.machine.pc =
            (if mid.machine.nr 61 ≤ 2 * s.G.length then x.addresses.replay else x.addresses.restartScan) ∧
          t.1 = {mid with machine := t.1.machine, work := mid.work + d} ∧ t.1.machine.halted = false ∧
          t.1.machine.nr 60 = s.G.length ∧ t.1.machine.nm = mid.machine.nm ∧ t.1.machine.rm = mid.machine.rm ∧
          t.1.machine.rr = mid.machine.rr ∧
          (∀ j, j ≠ 60 → j ≠ 9 → j ≠ 8 → t.1.machine.nr j = mid.machine.nr j) ∧ ValidGraph x.n s.G) at run
        rw [birth] at run
        obtain ⟨sameTape, branch, state, active, liveCount, nat, real, rr, registers, _⟩ := run
        have frame j (h8 : j ≠ 8) (h9 : j ≠ 9) (h60 : j ≠ 60) :
            last.machine.nr j = s.machine.nr j :=
          (registers j h60 h9 h8).trans (mids j h8)
        have disposition : p.retires s ↔ ¬ retain := by
          simp only [ExpanderLoopPhase.retires, mode, true_and]
          exact ⟨fun h => Nat.not_le_of_gt h.2, fun h => ⟨Nat.lt_of_not_ge short, Nat.lt_of_not_ge h⟩⟩
        have cost : dispatchTicks + callbackTicks ≤ 10 := by
          dsimp only [dispatchTicks, callbackTicks]
          rw [if_neg short]
          split <;> decide
        refine ⟨dispatchTicks + callbackTicks, cost, ?_⟩
        rw [Function.iterate_add_apply, first]
        refine ⟨sameTape, ⟨?_, ?_, ?_, active, nat, real, frame, ?_,
          fun _ => liveCount, fun _ _ _ => liveCount⟩⟩
        · intro stays
          have keep : retain := by by_contra h; exact stays (disposition.mpr h)
          simpa only [dispatchTicks, retain, keep, if_true] using branch
        · intro retires
          have drop := disposition.mp retires
          simpa only [dispatchTicks, retain, drop, if_false] using branch
        · change last = {s with machine := last.machine, work := s.work + (dispatchTicks+callbackTicks)}
          have hs : last = {mid with machine := last.machine, work := mid.work + dispatchTicks} := state
          refine hs.trans ?_
          change {s with machine := last.machine, work := s.work + callbackTicks + dispatchTicks} =
            {s with machine := last.machine, work := s.work + (dispatchTicks+callbackTicks)}
          rw [show s.work + callbackTicks + dispatchTicks = s.work + (dispatchTicks+callbackTicks) by omega]
        · intro pc
          exact expanderActiveChildState_frame pc (frame 1 (by decide) (by decide) (by decide))
            (frame 2 (by decide) (by decide) (by decide)) (frame 56 (by decide) (by decide) (by decide))
            (active.trans hLive.symm) (fun j hj => ⟨frame j (by omega) (by omega) (by omega), congrFun rr j⟩)
            (fun i _ => ⟨congrFun nat i, congrFun real i⟩)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderContextZeroAddress_correct (s : ArithmeticState) (dst : ℕ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hDst : dst ≠ 1) :
    let t := (arithmeticStep (expanderContextZeroAddressCode dst))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧ t.nr dst = s.nr 0 * 2 ^ s.nr 2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j ∉ [3, 4, 5, 6, dst] → t.nr j = s.nr j) := by
  let P := expanderContextZeroAddressCode dst
  let step := arithmeticStep P
  let u := step^[4 * s.nr 2 + 6] s
  have hAddr := contextAddressCode_correct [.natSub dst 4 1] s hPC hLive
  obtain ⟨hAt, hActive, hValue, hNat, hReal, _, _⟩ := hAddr
  change u.pc = 9 at hAt
  change u.halted = false at hActive
  change u.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) at hValue
  change u.nm = s.nm at hNat
  change u.rm = s.rm at hReal
  have hFrame (j ticks : ℕ) (hj : j ∉ [3, 4, 5, 6, dst]) : (step^[ticks] s).nr j = s.nr j := by
    apply arithmeticRegister_frame P false j _ s ticks
    intro op ho hw
    have h := List.mem_map_of_mem (f := writtenRegister) ho
    rw [hw] at h
    simp [P, expanderContextZeroAddressCode, contextAddressCode, writtenRegister] at h hj
    tauto
  have hCtx : u.nr 1 = s.nr 1 := hFrame 1 _ (by simp [Ne.symm hDst])
  have hFetch : P[9]? = some (.natSub dst 4 1) := rfl
  have hTail : step u = {u with pc := 10, nr := Function.update u.nr dst (s.nr 0 * 2 ^ s.nr 2)} := by
    simp [step, arithmeticStep, hAt, hActive, hFetch, hValue, hCtx, contextAddress]
  have hWhole : step^[4 * s.nr 2 + 7] s =
      {u with pc := 10, nr := Function.update u.nr dst (s.nr 0 * 2 ^ s.nr 2)} := by
    rw [show 4 * s.nr 2 + 7 = (4 * s.nr 2 + 6) + 1 by omega, Function.iterate_succ_apply', hTail]
  change let t := step^[4 * s.nr 2 + 7] s; _
  dsimp only
  refine ⟨by rw [hWhole], by rw [hWhole]; exact hActive,
    by rw [hWhole]; simp, by rw [hWhole]; exact hNat, by rw [hWhole]; exact hReal,
    fun j hj => hFrame j _ hj⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPrepareReplay_correct (s : ArithmeticState)
    (hPC : s.pc = 0) (hLive : s.halted = false) :
    let t := (arithmeticStep expanderPrepareReplayCode)^[4 * s.nr 2 + 16] s
    t.pc = 19 ∧ t.halted = false ∧
      t.nr 35 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧
      t.nr 36 = 2 * (3 * s.nr 61) + 1 ∧ t.nr 37 = s.nr 2 + 2 ∧
      t.nr 40 = s.nr 40 ∧ t.nr 41 = s.nr 41 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  let step := arithmeticStep expanderPrepareReplayCode
  let u := step^[9] s
  have setup : u.pc = 9 ∧ u.halted = false ∧ u.nr 0 = s.nr 56 + 5 ∧
      u.nr 36 = 2 * (3 * s.nr 61) + 1 ∧ u.nr 37 = s.nr 2 + 2 ∧
      u.nr 40 = s.nr 40 ∧ u.nr 41 = s.nr 41 ∧ u.nr 56 = s.nr 56 ∧
      u.nr 1 = s.nr 1 ∧ u.nr 2 = s.nr 2 ∧ u.nm = s.nm ∧ u.rm = s.rm := by
    simp [u, step, expanderPrepareReplayCode, prepareReplayControl, arithmeticStep,
      Function.iterate_succ_apply', hPC, hLive] <;> omega
  obtain ⟨hAt, hActive, hBase, hGuard, hWidth, hEnd, hStride, hArena, hCtx, hBits, hNat, hReal⟩ := setup
  let reset := {u with pc := 0}
  have hPre : shiftPC 9 reset = u := by simp [shiftPC, reset, ← hAt]
  have hRaw := expanderContextZeroAddress_correct reset 35 rfl hActive (by decide)
  have hBits' : reset.nr 2 = s.nr 2 := hBits
  dsimp only at hRaw
  rw [hBits'] at hRaw
  obtain ⟨hPC', hLive', hAddress, hNat', hReal', hFrame⟩ := hRaw
  have merge := relocateBranch_liveRun prepareReplayControl (expanderContextZeroAddressCode 35) []
    reset (4 * s.nr 2 + 7) hLive'
  let v := (arithmeticStep (expanderContextZeroAddressCode 35))^[4 * s.nr 2 + 7] reset
  have mount : step^[4 * s.nr 2 + 7] u = shiftPC 9 v := by
    simpa only [step, expanderPrepareReplayCode, List.append_nil, hPre, v,
      show prepareReplayControl.length = 9 from rfl] using merge
  have hAddr : v.nr 35 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 := by
    change v.nr 35 = u.nr 0 * 2 ^ s.nr 2 at hAddress
    rw [hAddress, hBase]
    simp [ledgerLogAddress, contextAddress]
  dsimp only
  rw [show 4 * s.nr 2 + 16 = (4 * s.nr 2 + 7) + 9 by omega, Function.iterate_add_apply,
    show step^[9] s = u from rfl, mount]
  refine ⟨congrArg (9 + ·) hPC', hLive', hAddr, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hNat'.trans hNat, hReal'.trans hReal⟩
  · exact (hFrame 36 (by decide)).trans hGuard
  · exact (hFrame 37 (by decide)).trans hWidth
  · exact (hFrame 40 (by decide)).trans hEnd
  · exact (hFrame 41 (by decide)).trans hStride
  · exact (hFrame 56 (by decide)).trans hArena
  · exact (hFrame 1 (by decide)).trans hCtx
  · exact (hFrame 2 (by decide)).trans hBits

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderOutputCell_correct (s : ArithmeticState) (pc addr : ℕ)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hSrc : s.nr 0 = s.nr 56 + childDataCell addr) (hDst : s.nr 8 = addr)
    (hBelow : addr < s.nr 56) :
    let t := (arithmeticStep expanderOutputCellCode)^[4 * s.nr 2 + 10] s
    t.pc = 13 ∧ t.halted = false ∧
      t.nm = Function.update s.nm addr ((activeChildState s pc).nm addr) ∧
      t.rm = Function.update s.rm addr ((activeChildState s pc).rm addr) ∧
      (∀ j ≥ s.nr 56, t.nm j = s.nm j ∧ t.rm j = s.rm j) := by
  let finish : List ArithmeticInstruction := [.natLoad 7 4, .realLoad 7 4, .natStore 8 7, .realStore 8 7]
  let u := (arithmeticStep expanderOutputCellCode)^[4 * s.nr 2 + 6] s
  obtain ⟨hAt, hLive, hAddr, hNat, hReal, _, _⟩ := contextAddressCode_correct finish s hPC hActive
  change u.pc = 9 at hAt
  change u.halted = false at hLive
  change u.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) at hAddr
  rw [hSrc] at hAddr
  change u.nr 4 = physicalChildCell s addr at hAddr
  change u.nm = s.nm at hNat
  change u.rm = s.rm at hReal
  have hSafe : ∀ op ∈ expanderOutputCellCode, writtenRegister op ≠ some (false, 8) := by
    intro op ho hw
    have h := List.mem_map_of_mem (f := writtenRegister) ho
    rw [hw] at h
    simpa [expanderOutputCellCode, contextAddressCode, writtenRegister] using h
  have hKeep := arithmeticRegister_frame expanderOutputCellCode false 8 hSafe s (4 * s.nr 2 + 6)
  change u.nr 8 = s.nr 8 at hKeep
  rw [hDst] at hKeep
  let step := arithmeticStep expanderOutputCellCode
  have hTail :
      let t := step^[4] u
      t.pc = 13 ∧ t.halted = false ∧
        t.nm = Function.update s.nm addr ((activeChildState s pc).nm addr) ∧
        t.rm = Function.update s.rm addr ((activeChildState s pc).rm addr) := by
    change let t := step^[4] u
      t.pc = 13 ∧ t.halted = false ∧
        t.nm = Function.update s.nm addr (s.nm (physicalChildCell s addr)) ∧
        t.rm = Function.update s.rm addr (s.rm (physicalChildCell s addr))
    simp [step, arithmeticStep, Function.iterate_succ_apply', expanderOutputCellCode,
      contextAddressCode, hAt, hLive, hAddr, hNat, hReal, hKeep]
  dsimp only
  rw [show 4 * s.nr 2 + 10 = 4 + (4 * s.nr 2 + 6) by omega, Function.iterate_add_apply]
  change (step^[4] u).pc = 13 ∧ _
  obtain ⟨hEnd, hEndLive, hEndN, hEndR⟩ := hTail
  refine ⟨hEnd, hEndLive, hEndN, hEndR, ?_⟩
  intro j hj
  have hNe : j ≠ addr := by omega
  rw [hEndN, hEndR, Function.update_of_ne hNe, Function.update_of_ne hNe]
  exact ⟨rfl, rfl⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The scheduler encodes the written bank in the low bit. The verified
quotient block recovers the logical output address in polylogarithmic time
after a bounds check on the encoded record. -/
theorem expanderOutputDecode_correct (s : ArithmeticState) (bits addr : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hRecord : s.nr 31 = encodeLoggedStore (bank, addr))
    (hSize : addr < 2 ^ bits) (hBits : s.nr 32 = bits)
    (hZero : s.nr 8 = 0) (hOne : s.nr 9 = 1) (hPrefix : s.nr 33 = 0) :
    ∃ ticks ≤ 1 + bits * (11 + 4 * bits),
      let t := (arithmeticStep (schedulerQuotientCode false))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = addr ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j) := by
  have hValue : s.nr 31 = 2 * addr + (if bank then 1 else 0) := hRecord
  have hThreshold : s.nr 31 < smallDivisor false * 2 ^ bits := by
    rw [hValue]
    cases bank <;> simp [smallDivisor] <;> omega
  have hStart : s.nr 33 = s.nr 31 / (smallDivisor false * 2 ^ bits) := by
    rw [hPrefix, Nat.div_eq_of_lt hThreshold]
  have hAddress : s.nr 31 / smallDivisor false = addr := by
    rw [hValue]
    cases bank <;> simp [smallDivisor] <;> omega
  simpa only [hAddress] using schedulerQuotient_correct false s bits hPC hActive hBits hZero hOne hStart

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderOutputRecord_gate (s : ArithmeticState) (addr cap : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hRecord : s.nm (s.nr 35) = encodeLoggedStore (bank, addr))
    (hCap : s.nr 36 = 2 * cap + 1) :
    let ticks := if addr ≤ cap then 6 else 2
    let t := (arithmeticStep expanderOutputRecordCode)^[ticks] s
    t.pc = (if addr ≤ cap then 6 else 39) ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      (addr ≤ cap → t.nr 31 = encodeLoggedStore (bank, addr) ∧ t.nr 32 = s.nr 37 ∧
        t.nr 33 = 0 ∧ t.nr 8 = 0 ∧ t.nr 9 = 1) := by
  have hCompare : encodeLoggedStore (bank, addr) ≤ 2 * cap + 1 ↔ addr ≤ cap := by
    cases bank <;> simp [encodeLoggedStore] <;> omega
  by_cases hInside : addr ≤ cap <;>
    simp [expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, arithmeticStep,
      Function.iterate_succ_apply', hPC, hActive, hRecord, hCap, hCompare, hInside]

theorem expanderOutputRecord_addresses (s : ArithmeticState) (addr : ℕ)
    (hPC : s.pc = 20) (hActive : s.halted = false) (hAddr : s.nr 33 = addr) :
    let t := (arithmeticStep expanderOutputRecordCode)^[6] s
    t.pc = 26 ∧ t.halted = false ∧ t.nr 8 = addr ∧ t.nr 0 = s.nr 56 + childDataCell addr ∧
      t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  simp [expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, schedulerQuotientCode,
    expanderRecordAddressSetup, arithmeticStep, Function.iterate_succ_apply', hPC, hActive, hAddr,
    childDataCell] <;> omega

/-- The quotient block and address calculation reach the existing copy
block with the same memory, context, and stride. -/
theorem expanderOutputRecord_prepared (s : ArithmeticState) (addr cap : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hRecord : s.nm (s.nr 35) = encodeLoggedStore (bank, addr))
    (hCap : s.nr 36 = 2 * cap + 1) (hInside : addr ≤ cap) (hBits : addr < 2 ^ s.nr 37) :
    ∃ ticks ≤ 13 + s.nr 37 * (11 + 4 * s.nr 37),
      let t := (arithmeticStep expanderOutputRecordCode)^[ticks] s
      t.pc = 26 ∧ t.halted = false ∧ t.nr 8 = addr ∧ t.nr 0 = s.nr 56 + childDataCell addr ∧
      t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  let f := arithmeticStep expanderOutputRecordCode
  let gate := f^[6] s
  have hGate := expanderOutputRecord_gate s addr cap bank hPC hActive hRecord hCap
  simp only [if_pos hInside] at hGate
  obtain ⟨hGatePC, hGateActive, hGateNat, hGateReal, hRegisters⟩ := hGate
  obtain ⟨hTag, hSize, hZero, hScratch, hOne⟩ := hRegisters hInside
  let reset := {gate with pc := 0}
  have hMountGate : shiftPC 6 reset = gate := by
    change gate.pc = 6 at hGatePC
    simp [shiftPC, reset, ← hGatePC]
  obtain ⟨q, hQ, hPCQ, hActiveQ, hAddr, hNat, hReal, _, hKeep⟩ :=
    expanderOutputDecode_correct reset (s.nr 37) addr bank rfl hGateActive hTag
      hBits hSize hScratch hOne hZero
  let decoded := (arithmeticStep (schedulerQuotientCode false))^[q] reset
  let rawTail := expanderRecordAddressSetup ++ expanderOutputCellCode.map (relocateBranch 26)
  have hWhole : f^[q] gate = shiftPC 6 decoded := by
    have hMounted := relocateBranch_liveRun expanderRecordGate (schedulerQuotientCode false)
      rawTail reset q hActiveQ
    simpa only [expanderOutputRecordCode, expanderRecordPrefix, List.append_assoc, rawTail,
      f, show expanderRecordGate.length = 6 from rfl, hMountGate, decoded] using hMounted
  have hAfter := expanderOutputRecord_addresses (shiftPC 6 decoded) addr (by
    change 6 + decoded.pc = 20
    rw [show decoded.pc = 14 from hPCQ]) hActiveQ hAddr
  have hCompare : encodeLoggedStore (bank, addr) ≤ 2 * cap + 1 := by
    cases bank <;> simp [encodeLoggedStore] <;> omega
  have hFixed (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 56) : decoded.nr j = s.nr j := by
    have hKeepGate : gate.nr j = s.nr j := by
      rcases hj with rfl | rfl | rfl <;>
        simp [gate, f, expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate,
          arithmeticStep, Function.iterate_succ_apply', hPC, hActive, hRecord, hCap, hCompare]
    exact (hKeep j (by omega) (by omega) (by omega) (by omega) (by omega)).trans hKeepGate
  refine ⟨6 + (q + 6), by omega, ?_⟩
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [show 6 + (q + 6) = 6 + q + 6 by omega, Function.iterate_add_apply f (6 + q) 6,
    Function.iterate_add_apply f 6 q, show f^[6] s = gate from rfl, hWhole]
  obtain ⟨hEnd, hLive, hDst, hSource, h1, h2, h56, hN, hR⟩ := hAfter
  change _ = decoded.nr 56 + childDataCell addr at hSource
  rw [hFixed 56 (by decide)] at hSource
  refine ⟨hEnd, hLive, hDst, hSource, ?_, ?_, ?_, hN.trans (hNat.trans hGateNat), hR.trans (hReal.trans hGateReal)⟩
  · exact h1.trans (hFixed 1 (by decide))
  · exact h2.trans (hFixed 2 (by decide))
  · exact h56.trans (hFixed 56 (by decide))

/-- One record either changes no output cell or copies both final fields
of its address. In both cases it reaches the same loop continuation. -/
theorem expanderOutputRecord_correct (s : ArithmeticState) (pc addr cap : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hRecord : s.nm (s.nr 35) = encodeLoggedStore (bank, addr))
    (hCap : s.nr 36 = 2 * cap + 1) (hBits : cap < 2 ^ s.nr 37) (hRegion : cap < s.nr 56) :
    ∃ ticks ≤ 23 + s.nr 37 * (11 + 4 * s.nr 37) + 4 * s.nr 2,
      let t := (arithmeticStep expanderOutputRecordCode)^[ticks] s
      t.pc = 39 ∧ t.halted = false ∧
      t.nm = (if addr ≤ cap then
        Function.update s.nm addr ((activeChildState s pc).nm addr) else s.nm) ∧
      t.rm = (if addr ≤ cap then
        Function.update s.rm addr ((activeChildState s pc).rm addr) else s.rm) := by
  by_cases hInside : addr ≤ cap
  · obtain ⟨prep, hPrep, hRun⟩ := expanderOutputRecord_prepared s addr cap bank hPC hActive hRecord
      hCap hInside (hInside.trans_lt hBits)
    let run := arithmeticStep expanderOutputRecordCode
    let u := run^[prep] s
    obtain ⟨hPCU, hLive, hDst, hSrc, hCtx, hStride, hBase, hNat, hReal⟩ := hRun
    change u.nr 1 = s.nr 1 at hCtx
    change u.nr 2 = s.nr 2 at hStride
    change u.nr 56 = s.nr 56 at hBase
    change u.nm = s.nm at hNat
    change u.rm = s.rm at hReal
    let start := {u with pc := 0}
    have hStart : shiftPC 26 start = u := by
      change u.pc = 26 at hPCU
      simp [shiftPC, start, ← hPCU]
    have hSource : start.nr 0 = start.nr 56 + childDataCell addr := by
      change u.nr 0 = u.nr 56 + childDataCell addr
      rw [hBase, hSrc]
    have hBelow : addr < start.nr 56 := by
      change addr < u.nr 56
      rw [hBase]
      exact hInside.trans_lt hRegion
    have hCopy := expanderOutputCell_correct start pc addr rfl hLive hSource hDst hBelow
    obtain ⟨hEnd, hEndLive, hCellN, hCellR, _⟩ := hCopy
    let copy := (arithmeticStep expanderOutputCellCode)^[4 * u.nr 2 + 10] start
    have hMount : run^[4 * u.nr 2 + 10] u = shiftPC 26 copy := by
      have h := relocateBranch_liveRun expanderRecordPrefix expanderOutputCellCode []
        start (4 * u.nr 2 + 10) hEndLive
      simpa only [expanderOutputRecordCode, List.append_nil, run,
        show expanderRecordPrefix.length = 26 from rfl, hStart, copy] using h
    have hViewN : (activeChildState start pc).nm addr = (activeChildState s pc).nm addr := by
      simp only [activeChildState, contextBankView, childDataCell, contextAddress, start,
        hBase, hCtx, hStride, hNat]
    have hViewR : (activeChildState start pc).rm addr = (activeChildState s pc).rm addr := by
      simp only [activeChildState, contextBankView, childDataCell, contextAddress, start,
        hBase, hCtx, hStride, hReal]
    refine ⟨(4 * u.nr 2 + 10) + prep, by rw [hStride]; omega, ?_⟩
    dsimp only
    rw [Function.iterate_add_apply, hMount, if_pos hInside, if_pos hInside]
    change copy.nm = Function.update u.nm addr ((activeChildState start pc).nm addr) at hCellN
    change copy.rm = Function.update u.rm addr ((activeChildState start pc).rm addr) at hCellR
    rw [hNat, hViewN] at hCellN
    rw [hReal, hViewR] at hCellR
    exact ⟨congrArg (26 + ·) hEnd, hEndLive, hCellN, hCellR⟩
  · have hGate := expanderOutputRecord_gate s addr cap bank hPC hActive hRecord hCap
    simp only [if_neg hInside] at hGate ⊢
    obtain ⟨hExit, hLive, hN, hR, _⟩ := hGate
    exact ⟨2, by omega, hExit, hLive, hN, hR⟩

theorem expanderOutputRecord_registers (s : ArithmeticState) (ticks j : ℕ)
    (hj : j ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 32, 33] : List ℕ)) :
    ((arithmeticStep expanderOutputRecordCode)^[ticks] s).nr j = s.nr j := by
  apply arithmeticRegister_frame expanderOutputRecordCode false j _ s ticks
  intro op hOp hWritten
  have hMapped := List.mem_map_of_mem (f := writtenRegister) hOp
  rw [hWritten] at hMapped
  exact hj (by
    simp [expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, schedulerQuotientCode,
      expanderRecordAddressSetup, expanderOutputCellCode, contextAddressCode, relocateBranch,
      writtenRegister] at hMapped ⊢
    tauto)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def outputReplayControl := [1, 2, 36, 37, 40, 41, 56]

theorem expanderOutputLog_stop (s : ArithmeticState)
    (hPC : s.pc = 0) (hActive : s.halted = false) (hDone : s.nr 40 ≤ s.nr 35) :
    arithmeticStep expanderOutputLogCode s = {s with pc := 42} := by
  simp [expanderOutputLogCode, outputReplayEntry, arithmeticStep, hPC, hActive, hDone]

/-- One pass of the output replay follows a verified record, preserves
the compiler's addressing metadata, and advances the log pointer. -/
theorem expanderOutputLog_one (s : ArithmeticState) (pc addr cap : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false) (hMore : s.nr 35 < s.nr 40)
    (hRecord : s.nm (s.nr 35) = encodeLoggedStore (bank, addr))
    (hCap : s.nr 36 = 2 * cap + 1) (hBits : cap < 2 ^ s.nr 37) (hRegion : cap < s.nr 56) :
    ∃ ticks ≤ 26 + s.nr 37 * (11 + 4 * s.nr 37) + 4 * s.nr 2,
      let t := (arithmeticStep expanderOutputLogCode)^[ticks] s
      t.pc = 0 ∧ t.halted = false ∧ t.nr 35 = s.nr 35 + s.nr 41 ∧
      (∀ j ∈ outputReplayControl, t.nr j = s.nr j) ∧
      t.nm = (if addr ≤ cap then Function.update s.nm addr ((activeChildState s pc).nm addr) else s.nm) ∧
      t.rm = (if addr ≤ cap then Function.update s.rm addr ((activeChildState s pc).rm addr) else s.rm) := by
  let run := arithmeticStep expanderOutputLogCode
  have hHead : run s = shiftPC 1 s := by
    simp [run, expanderOutputLogCode, outputReplayEntry, arithmeticStep, hPC, hActive,
      shiftPC, Nat.not_le_of_lt hMore]
  obtain ⟨r, hR, hExit, hLive, hNat, hReal⟩ := expanderOutputRecord_correct s pc addr cap bank
    hPC hActive hRecord hCap hBits hRegion
  let out := (arithmeticStep expanderOutputRecordCode)^[r] s
  have hBody : run^[r] (shiftPC 1 s) = shiftPC 1 out := by
    have h := relocateBranch_liveRun outputReplayEntry expanderOutputRecordCode outputReplayBack s r hLive
    simpa only [expanderOutputLogCode, outputReplayEntry, List.length_cons, List.length_nil, Nat.zero_add,
      run, out] using h
  have hKeep (j : ℕ) (hj : j ∈ outputReplayControl ∨ j = 35) : out.nr j = s.nr j := by
    apply expanderOutputRecord_registers
    simp [outputReplayControl] at hj ⊢
    omega
  have hAt : (shiftPC 1 out).pc = 40 := by
    change 1 + out.pc = 40
    rw [show out.pc = 39 from hExit]
  have hOutLive : (shiftPC 1 out).halted = false := hLive
  have hTail : run^[2] (shiftPC 1 out) =
      {out with pc := 0, nr := Function.update out.nr 35 (out.nr 35 + out.nr 41)} := by
    have h40 : expanderOutputLogCode[40]? = some (.natAdd 35 35 41) := rfl
    have h41 : expanderOutputLogCode[41]? = some (.jump 0) := rfl
    change out.halted = false at hLive
    let next := {out with pc := 41, nr := Function.update out.nr 35 (out.nr 35 + out.nr 41)}
    have first : run (shiftPC 1 out) = next := by
      change arithmeticStep expanderOutputLogCode (shiftPC 1 out) = next
      have hPos : 1 + out.pc = 40 := hAt
      simp only [arithmeticStep, shiftPC, next, hLive, Bool.false_eq_true, if_false, hPos, h40]
    have second : run next = {out with pc := 0, nr := Function.update out.nr 35 (out.nr 35 + out.nr 41)} := by
      change arithmeticStep expanderOutputLogCode next = _
      have hl : next.halted = false := hLive
      have hp : next.pc = 41 := rfl
      simp only [arithmeticStep, hl, Bool.false_eq_true, if_false, hp, h41, next, hLive]
    rw [Function.iterate_succ_apply', Function.iterate_one, first, second]
  refine ⟨2 + (r + 1), by omega, ?_⟩
  change let t := run^[2 + (r + 1)] s; _
  rw [Function.iterate_add_apply run 2 (r + 1), Function.iterate_add_apply run r 1,
    Function.iterate_one, hHead, hBody, hTail]
  refine ⟨rfl, hLive, ?_, ?_, hNat, hReal⟩
  · simp [hKeep 35 (Or.inr rfl), hKeep 41 (by decide)]
  · intro j hj
    have hNe : j ≠ 35 := by
      simp [outputReplayControl] at hj
      omega
    exact (Function.update_of_ne hNe ..).trans (hKeep j (Or.inl hj))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def replayOutputCells {α : Type} (old current : ℕ → α) (addresses : List ℕ) : ℕ → α :=
  addresses.foldl (fun cells a => Function.update cells a (current a)) old

theorem replayOutputCells_apply {α : Type} (old current : ℕ → α)
    (addresses : List ℕ) (i : ℕ) :
    replayOutputCells old current addresses i = if i ∈ addresses then current i else old i := by
  induction addresses generalizing old with
  | nil => simp [replayOutputCells]
  | cons a tail ih =>
      change replayOutputCells (Function.update old a (current a)) current tail i = _
      simp only [ih, List.mem_cons]
      by_cases hi : i ∈ tail
      · simp [hi]
      · by_cases ha : i = a <;> simp [hi, ha, Function.update_apply]

/-- Copying the final values of the logged output addresses recovers the
child's exact checkpoint. Repeated stores need no deduplication, and any
stores outside the reserved output capacity can be skipped. -/
theorem expanderReplayedOutput_correct (childBefore childAfter parent : ArithmeticState)
    (log : List (Bool × ℕ)) (capacity : ℕ)
    (hTrace : ChildStoreTrace childBefore log childAfter)
    (hNat : ∀ a ≤ 3 * capacity, parent.nm a = childBefore.nm a)
    (hReal : ∀ a ≤ 3 * capacity, parent.rm a = childBefore.rm a)
    (hOutput : childAfter.nm 0 ≤ capacity) :
    let addresses := (log.map Prod.snd).filter (· ≤ 3 * capacity)
    let replayed := {parent with
      nm := replayOutputCells parent.nm childAfter.nm addresses
      rm := replayOutputCells parent.rm childAfter.rm addresses}
    (∀ a ≤ 3 * capacity, replayed.nm a = childAfter.nm a ∧ replayed.rm a = childAfter.rm a) ∧
      readOutput replayed = readOutput childAfter := by
  let addresses := (log.map Prod.snd).filter (· ≤ 3 * capacity)
  let replayed := {parent with
    nm := replayOutputCells parent.nm childAfter.nm addresses
    rm := replayOutputCells parent.rm childAfter.rm addresses}
  have hCopy (a : ℕ) (ha : a ≤ 3 * capacity) :
      replayed.nm a = childAfter.nm a ∧ replayed.rm a = childAfter.rm a := by
    change replayOutputCells parent.nm childAfter.nm addresses a = childAfter.nm a ∧
      replayOutputCells parent.rm childAfter.rm addresses a = childAfter.rm a
    rw [replayOutputCells_apply, replayOutputCells_apply]
    by_cases hPresent : a ∈ addresses
    · simp [hPresent]
    · have hNot (bank : Bool) : (bank, a) ∉ log := by
        intro hMem
        apply hPresent
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(bank, a), hMem, rfl⟩, by simpa using ha⟩
      simp only [if_neg hPresent]
      exact ⟨(hNat a ha).trans ((hTrace.outside a).1 (hNot false)).symm,
        (hReal a ha).trans ((hTrace.outside a).2 (hNot true)).symm⟩
  refine ⟨hCopy, ?_⟩
  change readOutput replayed = readOutput childAfter
  unfold readOutput
  rw [(hCopy 0 (by omega)).1]
  apply List.map_congr_left
  intro i hi
  have hBound := List.mem_range.mp hi
  rw [(hCopy (3 * i + 1) (by omega)).1, (hCopy (3 * i + 2) (by omega)).1,
    (hCopy (3 * i + 3) (by omega)).1, (hCopy i (by omega)).2]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem outputReplay_childMemory (s t : ArithmeticState) (pc : ℕ)
    (hCtx : t.nr 1 = s.nr 1) (hBits : t.nr 2 = s.nr 2) (hBase : t.nr 56 = s.nr 56)
    (hMemory : ∀ a ≥ s.nr 56, t.nm a = s.nm a ∧ t.rm a = s.rm a) :
    (activeChildState t pc).nm = (activeChildState s pc).nm ∧
    (activeChildState t pc).rm = (activeChildState s pc).rm := by
  have above (i : ℕ) :
      s.nr 56 ≤ contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + childDataCell i) := by
    have hPower : 0 < (2 : ℕ) ^ s.nr 2 := by positivity
    have hScale := Nat.le_mul_of_pos_right (s.nr 56 + childDataCell i) hPower
    unfold contextAddress
    omega
  constructor
  · funext i
    simpa only [activeChildState, contextBankView, hCtx, hBits, hBase] using
      (hMemory _ (above i)).1
  · funext i
    simpa only [activeChildState, contextBankView, hCtx, hBits, hBase] using
      (hMemory _ (above i)).2

/-- The actual RAM loop copies only addresses that fit the output area
and ends at the publication continuation. The compiled child ledger and
context memory are above that area throughout the loop. -/
theorem expanderOutputLog_correct (s : ArithmeticState) (pc cap : ℕ) (log : List (Bool × ℕ))
    (hPC : s.pc = 0) (hActive : s.halted = false) (hStride : 0 < s.nr 41)
    (hEnd : s.nr 40 = s.nr 35 + log.length * s.nr 41)
    (hLog : ∀ i (hi : i < log.length),
      s.nm (s.nr 35 + i * s.nr 41) = encodeLoggedStore log[i])
    (hStart : s.nr 56 ≤ s.nr 35)
    (hCap : s.nr 36 = 2 * cap + 1) (hBits : cap < 2 ^ s.nr 37) (hRegion : cap < s.nr 56) :
    ∃ ticks ≤ 1 + log.length * (26 + s.nr 37 * (11 + 4 * s.nr 37) + 4 * s.nr 2),
      let t := (arithmeticStep expanderOutputLogCode)^[ticks] s
      let addresses := (log.map Prod.snd).filter (· ≤ cap)
      t.pc = 42 ∧ t.halted = false ∧ t.nr 35 = s.nr 40 ∧
      (∀ j ∈ outputReplayControl, t.nr j = s.nr j) ∧
      t.nm = replayOutputCells s.nm (activeChildState s pc).nm addresses ∧
      t.rm = replayOutputCells s.rm (activeChildState s pc).rm addresses := by
  classical
  induction log generalizing s with
  | nil =>
      simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hEnd
      refine ⟨1, by simp, ?_⟩
      rw [Function.iterate_one, expanderOutputLog_stop s hPC hActive hEnd.le]
      simp [hActive, hEnd, replayOutputCells]
  | cons head tail ih =>
      obtain ⟨bank, addr⟩ := head
      have hMore : s.nr 35 < s.nr 40 := by
        rw [hEnd]
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      have hHead : s.nm (s.nr 35) = encodeLoggedStore (bank, addr) := by
        have hRow := hLog 0 (by simp)
        change s.nm (s.nr 35 + 0 * s.nr 41) = encodeLoggedStore (bank, addr) at hRow
        simpa only [Nat.zero_mul, Nat.add_zero] using hRow
      obtain ⟨r, hR, hOne⟩ := expanderOutputLog_one s pc addr cap bank hPC hActive hMore
        hHead hCap hBits hRegion
      let u := (arithmeticStep expanderOutputLogCode)^[r] s
      obtain ⟨hZero, hLive, hPos, hControl, hNat, hReal⟩ := hOne
      have hCtx : u.nr 1 = s.nr 1 := hControl 1 (by decide)
      have hStrideBits : u.nr 2 = s.nr 2 := hControl 2 (by decide)
      have hBase : u.nr 56 = s.nr 56 := hControl 56 (by decide)
      have hStep : u.nr 41 = s.nr 41 := hControl 41 (by decide)
      have hGuard : u.nr 40 = s.nr 40 := hControl 40 (by decide)
      have hWidth : u.nr 37 = s.nr 37 := hControl 37 (by decide)
      have hCapacity : u.nr 36 = s.nr 36 := hControl 36 (by decide)
      have hUpper (a : ℕ) (ha : s.nr 56 ≤ a) : u.nm a = s.nm a ∧ u.rm a = s.rm a := by
        rw [hNat, hReal]
        by_cases hIn : addr ≤ cap
        · simp [hIn, Function.update_of_ne (show a ≠ addr by omega)]
        · simp [hIn]
      obtain ⟨hViewN, hViewR⟩ := outputReplay_childMemory s u pc hCtx hStrideBits hBase hUpper
      have hTailEnd : u.nr 40 = u.nr 35 + tail.length * u.nr 41 := by
        rw [hGuard, hPos, hStep, hEnd]
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      have hTailLog (i : ℕ) (hi : i < tail.length) :
          u.nm (u.nr 35 + i * u.nr 41) = encodeLoggedStore tail[i] := by
        rw [hPos, hStep, hUpper _ (by omega : s.nr 56 ≤ s.nr 35 + s.nr 41 + i * s.nr 41) |>.1]
        have hEq : s.nr 35 + s.nr 41 + i * s.nr 41 = s.nr 35 + (i+1) * s.nr 41 := by ring
        rw [hEq]
        have hRow := hLog (i + 1) (by simpa using Nat.succ_lt_succ hi)
        change s.nm (s.nr 35 + (i + 1) * s.nr 41) = encodeLoggedStore tail[i] at hRow
        exact hRow
      obtain ⟨q, hQ, hContinue⟩ := ih u hZero hLive (by rwa [hStep]) hTailEnd hTailLog
        (by rw [hBase, hPos]; omega) (hCapacity.trans hCap)
        (by rwa [hWidth]) (by rwa [hBase])
      rw [hWidth, hStrideBits] at hQ
      refine ⟨q+r, ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only
        rw [Function.iterate_add_apply]
        change let t := (arithmeticStep expanderOutputLogCode)^[q] u; _
        obtain ⟨hFinish, hAlive, hPtr, hControl', hN, hReal'⟩ := hContinue
        refine ⟨hFinish, hAlive, hPtr.trans hGuard, fun j hj => (hControl' j hj).trans (hControl j hj), ?_, ?_⟩
        · rw [hN, hViewN, hNat]
          by_cases hIn : addr ≤ cap <;> simp [replayOutputCells, hIn]
        · rw [hReal', hViewR, hReal]
          by_cases hIn : addr ≤ cap <;> simp [replayOutputCells, hIn]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderReplay_registers (s : ArithmeticState) (ticks : ℕ) :
    let t := (arithmeticStep expanderOutputLogCode)^[ticks] s
    (∀ j ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 32, 33, 35] : List ℕ), t.nr j = s.nr j) ∧
    (∀ j, j ≠ 7 → t.rr j = s.rr j) := by
  constructor
  · intro j hJ
    apply arithmeticRegister_frame expanderOutputLogCode false j _ s ticks
    intro op hOp hWritten
    have hMapped := List.mem_map_of_mem (f := writtenRegister) hOp
    rw [hWritten] at hMapped
    exact hJ (by
      simp [expanderOutputLogCode, outputReplayEntry, outputReplayBack,
        expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, schedulerQuotientCode,
        expanderRecordAddressSetup, expanderOutputCellCode, contextAddressCode, relocateBranch,
        writtenRegister] at hMapped ⊢
      tauto)
  · intro j hJ
    apply arithmeticRegister_frame expanderOutputLogCode true j _ s ticks
    intro op hOp hWritten
    have hMapped := List.mem_map_of_mem (f := writtenRegister) hOp
    rw [hWritten] at hMapped
    exact hJ (by
      simpa [expanderOutputLogCode, outputReplayEntry, outputReplayBack,
        expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, schedulerQuotientCode,
        expanderRecordAddressSetup, expanderOutputCellCode, contextAddressCode, relocateBranch,
        writtenRegister] using hMapped)

/-- Turn the compiler's store log segment into the input of the output
replay loop, with the cursor at the start of that segment. -/
theorem expanderReplayLog_ready (before s : ArithmeticState) (log : List (Bool × ℕ))
    (hLog : ChildLogSegment before s log) (hBits : s.nr 2 = before.nr 2)
    (hBase : s.nr 56 = before.nr 56)
    (hCursor : s.nr 35 = before.nr 40) (hConfigured : ChildLogConfigured s) :
    s.nr 40 = s.nr 35 + log.length * s.nr 41 ∧
      s.nr 56 ≤ s.nr 35 ∧
      (∀ i (hi : i < log.length), s.nm (s.nr 35 + i * s.nr 41) = encodeLoggedStore log[i]) := by
  obtain ⟨first, hFirst, hLast, hRecords⟩ := hLog
  have hPtr : s.nr 35 = ledgerLogAddress (s.nr 2) (s.nr 56) first := by
    rw [hCursor, hFirst, hBits, hBase]
  have address (i : ℕ) :
      s.nr 35 + i * s.nr 41 = ledgerLogAddress (s.nr 2) (s.nr 56) (first + i) := by
    rw [hPtr, hConfigured.stride]
    unfold ledgerLogAddress contextAddress
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [address, hBits, hBase]
    exact hLast
  · rw [hPtr]
    have hPow : 0 < (2 : ℕ) ^ s.nr 2 := by positivity
    unfold ledgerLogAddress contextAddress
    have hScale := Nat.le_mul_of_pos_right (s.nr 56 + 8 * first + 5) hPow
    omega
  · intro i hi
    rw [address, hBits, hBase]
    exact hRecords ⟨i, hi⟩

/-- The charged replay reaches the outer yield with exactly the
checkpoint produced by the child. Replaying a continuing phase costs
only the number of recorded stores times the address overhead. -/
theorem expanderReplayPublish_ready (pre suffix : OnlineProgram) (n m T bits capacity pc : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (childBefore : ArithmeticState) (log : List (Bool × ℕ))
    (hPC : s.machine.pc = 0) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hTrace : ChildStoreTrace childBefore log (activeChildState s.machine pc))
    (hNat : ∀ a ≤ 3 * capacity, s.machine.nm a = childBefore.nm a)
    (hReal : ∀ a ≤ 3 * capacity, s.machine.rm a = childBefore.rm a)
    (hOutput : (activeChildState s.machine pc).nm 0 ≤ capacity)
    (hStride : 0 < s.machine.nr 41) (hEnd : s.machine.nr 40 = s.machine.nr 35 + log.length * s.machine.nr 41)
    (hLog : ∀ i (hi : i < log.length),
      s.machine.nm (s.machine.nr 35 + i * s.machine.nr 41) = encodeLoggedStore log[i])
    (hStart : s.machine.nr 56 ≤ s.machine.nr 35) (hCap : s.machine.nr 36 = 2 * (3 * capacity) + 1)
    (hDecode : s.machine.nr 37 = bits) (hBits : 3 * capacity < 2 ^ bits)
    (hRegion : 3 * capacity < s.machine.nr 56) :
    let P := embedCoreBlock pre expanderOutputLogCode (.yield :: suffix)
    let start := {s with machine := shiftPC pre.length s.machine}
    ∃ ticks ≤ 1 + log.length * (26 + bits * (11 + 4 * bits) + 4 * s.machine.nr 2),
      let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] start
      t.machine.pc = pre.length + 42 ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      readOutput t.machine = readOutput (activeChildState s.machine pc) ∧
      (∀ a ≤ 3 * capacity, t.machine.nm a = (activeChildState s.machine pc).nm a ∧
        t.machine.rm a = (activeChildState s.machine pc).rm a) ∧
      (∀ a > 3 * capacity, t.machine.nm a = s.machine.nm a ∧ t.machine.rm a = s.machine.rm a) ∧
      (∀ j ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 32, 33, 35] : List ℕ),
        t.machine.nr j = s.machine.nr j) ∧
      (∀ current, activeChildState t.machine current = activeChildState s.machine current) := by
  obtain ⟨ticks, hTicks, hRaw⟩ := expanderOutputLog_correct s.machine pc (3 * capacity) log
    hPC hLive hStride hEnd hLog hStart hCap (by rwa [hDecode]) hRegion
  rw [hDecode] at hTicks
  let u := (arithmeticStep expanderOutputLogCode)^[ticks] s.machine
  obtain ⟨hEndPC, hActive, _, _, hNm, hRm⟩ := hRaw
  obtain ⟨hMatches, hOut⟩ := expanderReplayedOutput_correct childBefore (activeChildState s.machine pc)
    s.machine log capacity hTrace hNat hReal hOutput
  have hEq : readOutput u = readOutput (activeChildState s.machine pc) := by
    change (readOutput {s.machine with
      nm := replayOutputCells s.machine.nm (activeChildState s.machine pc).nm
        ((log.map Prod.snd).filter (· ≤ 3 * capacity))
      rm := replayOutputCells s.machine.rm (activeChildState s.machine pc).rm
        ((log.map Prod.snd).filter (· ≤ 3 * capacity))}) = _ at hOut
    have same := congrArg₂ (fun nm rm => readOutput ({nm := nm, rm := rm} : ArithmeticState)) hNm hRm
    exact same.trans hOut
  have hMounted := embedCoreBlock_liveRun pre expanderOutputLogCode (.yield :: suffix)
    n m 0 T eps G true S tape s ticks hDone hActive
  obtain ⟨hNR, hRR⟩ := expanderReplay_registers s.machine ticks
  have hOutside (a : ℕ) (ha : 3 * capacity < a) : u.nm a = s.machine.nm a ∧ u.rm a = s.machine.rm a := by
    have no : a ∉ ((log.map Prod.snd).filter (· ≤ 3 * capacity)) := by
      intro inside
      exact (Nat.not_le_of_gt ha) (by simpa using (List.mem_filter.mp inside).2)
    rw [hNm, hRm, replayOutputCells_apply, replayOutputCells_apply, if_neg no, if_neg no]
    exact ⟨rfl, rfl⟩
  refine ⟨ticks, hTicks, ?_⟩
  dsimp only
  rw [hMounted]
  refine ⟨congrArg (pre.length + ·) hEndPC, hActive, rfl, hEq, ?_, hOutside, hNR, ?_⟩
  · intro a ha
    have h := hMatches a ha
    exact ⟨(congrFun hNm a).trans h.1, (congrFun hRm a).trans h.2⟩
  · intro current
    apply expanderActiveChildState_frame current
    · exact hNR 1 (by decide)
    · exact hNR 2 (by decide)
    · exact hNR 56 (by decide)
    · exact hActive.trans hLive.symm
    · intro j hj
      exact ⟨hNR j (by simp; omega), hRR j (by omega)⟩
    · intro a ha
      exact hOutside a (hRegion.trans_le ha)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPrepare_registers (s : ArithmeticState) (ticks : ℕ) :
    let u := (arithmeticStep expanderPrepareReplayCode)^[ticks] s
    (∀ j ∉ ([0, 3, 4, 5, 6, 8, 35, 36, 37] : List ℕ), u.nr j = s.nr j) ∧ u.rr = s.rr := by
  constructor
  · intro j hj
    apply arithmeticRegister_frame expanderPrepareReplayCode false j _ s ticks
    intro op mem written
    have value := List.mem_map_of_mem (f := writtenRegister) mem
    rw [written] at value
    exact hj (by
      simp [expanderPrepareReplayCode, prepareReplayControl, expanderContextZeroAddressCode,
        contextAddressCode, relocateBranch, writtenRegister] at value ⊢
      tauto)
  · funext j
    apply arithmeticRegister_frame expanderPrepareReplayCode true j _ s ticks
    intro op mem written
    have value := List.mem_map_of_mem (f := writtenRegister) mem
    rw [written] at value
    simp [expanderPrepareReplayCode, prepareReplayControl, expanderContextZeroAddressCode,
      contextAddressCode, relocateBranch, writtenRegister] at value

/-- Move the callback's log cursor to the start and install the replay
address bounds, preserving the virtual checkpoint. -/
theorem expanderCoordinator_prepareRouted (D q K n m T slots : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).replay)
    (hDone : s.done = false) (hLive : s.machine.halted = false) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let ticks := 4 * s.machine.nr 2 + 16
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[ticks]) (s, tapes)).1
    ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.replay + expanderPrepareReplayCode.length ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      t.machine.nr 35 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0 ∧
      t.machine.nr 36 = 2 * (3 * s.machine.nr 61) + 1 ∧ t.machine.nr 37 = s.machine.nr 2 + 2 ∧
      t.machine.nr 40 = s.machine.nr 40 ∧ t.machine.nr 41 = s.machine.nr 41 ∧
      t.machine.nr 56 = s.machine.nr 56 ∧ t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j ∉ ([0, 3, 4, 5, 6, 8, 35, 36, 37] : List ℕ), t.machine.nr j = s.machine.nr j) ∧
      (∀ pc, activeChildState t.machine pc = activeChildState s.machine pc) ∧
      ∀ i < ticks, ((routed^[i]) (s, tapes)).1.machine.pc < A.replay + expanderPrepareReplayCode.length := by
  let A := expanderCoordinatorAddresses D q K
  let P := expanderCoordinatorProgram D q K
  let ticks := 4 * s.machine.nr 2 + 16
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  obtain ⟨front, rest, hFront, hCode⟩ := expanderCoordinator_replayLayout D q K
  change front.length = A.replay at hFront
  let suffix := expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode ++ (.yield :: rest)
  have hMount : P = embedCoreBlock front expanderPrepareReplayCode suffix := by
    change expanderCoordinatorProgram D q K = _
    rw [hCode]
    simp only [embedCoreBlock, suffix, expanderCoreAt, hFront, List.append_assoc] <;> rfl
  let raw := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep expanderPrepareReplayCode)^[ticks] raw.machine
  obtain ⟨uPC, live, logBase, cap, depth, logEnd, stride, base, slot, bits, nm, rm⟩ :=
    expanderPrepareReplay_correct raw.machine rfl hLive
  have hShift : {raw with machine := shiftPC front.length raw.machine} = s := by
    change s.machine.pc = A.replay at hPC
    simp only [raw, shiftPC, Nat.add_zero, hFront, ← hPC]
  let pad : OnlineProgram := List.replicate front.length (.core .halt)
  let body := expanderCoreAt A.replay expanderPrepareReplayCode
  let short := pad ++ body
  have padLen : pad.length = front.length := List.length_replicate
  have hShort : embedCoreBlock pad expanderPrepareReplayCode [] = short := by
    simp only [embedCoreBlock, short, body, expanderCoreAt, padLen, hFront, List.append_nil]
  have hFull : P = front ++ body ++ suffix := by
    rw [hMount]
    simp only [embedCoreBlock, body, expanderCoreAt, hFront, List.append_assoc]
  have hRun := embedCoreBlock_liveRun pad expanderPrepareReplayCode []
    n m 0 T eps G true S tape raw ticks hDone live
  rw [hShort, padLen, hShift] at hRun
  have count : ((onlineStep short n m 0 T eps G true S tape)^[ticks] s).history.2.2.length =
      s.history.2.2.length := by rw [hRun]
  have route := expander_routed_no_draw slots short n m T eps G S s tapes ticks count
  let advance (R : OnlineProgram) u x := onlineStep R n m 0 T eps G true S (fun _ => x) u
  let routed (R : OnlineProgram) := optionalSchedulerDraw (schedulerDrawStates R) (advance R)
    (fun u => popActivationTape (schedulerActiveSlot slots u))
  have shortDone : ((routed short)^[ticks] (s, tapes)).1.done = false := by
    rw [show (routed short)^[ticks] (s, tapes) = _ from route, hRun]
    exact hDone
  have shortLive : ((routed short)^[ticks] (s, tapes)).1.machine.halted = false := by
    rw [show (routed short)^[ticks] (s, tapes) = _ from route, hRun]
    exact live
  obtain ⟨same, inside⟩ := expanderRouted_interval front body suffix slots n m T ticks eps G true S
    (s, tapes) shortDone shortLive
  have compare (i : ℕ) (hi : i ≤ ticks) :
      ((routed P)^[i]) (s, tapes) = ((routed short)^[i]) (s, tapes) := by
    rw [hFull]
    exact same i hi
  dsimp only at route ⊢
  change ((routed P)^[ticks] (s, tapes)).2 = tapes ∧ _
  rw [compare ticks le_rfl, route, hRun]
  have hEnd : (shiftPC front.length u).pc = A.replay + expanderPrepareReplayCode.length := by
    change front.length + u.pc = _
    rw [hFront, show u.pc = 19 from uPC] <;> rfl
  obtain ⟨hRegs, hRRegs⟩ := expanderPrepare_registers raw.machine ticks
  refine ⟨rfl, hEnd, live, rfl, logBase, cap, depth, logEnd, stride, base, slot, bits, nm, rm, hRegs, ?_, ?_⟩
  · intro pc
    exact expanderActiveChildState_frame pc slot bits base (live.trans hLive.symm)
      (fun j high => ⟨hRegs j (by simp; omega), congrFun hRRegs j⟩)
      (fun i _ => ⟨congrFun nm i, congrFun rm i⟩)
  · intro i hi
    change ((routed P)^[i] (s, tapes)).1.machine.pc < _
    rw [compare i hi.le]
    have bound := (inside i hi).2
    change ((routed short)^[i] (s, tapes)).1.machine.pc < front.length + body.length at bound
    have endAddress : front.length + body.length =
        (expanderCoordinatorAddresses D q K).replay + expanderPrepareReplayCode.length := by
      rw [hFront]
      simp only [body, expanderCoreAt, List.length_map, A]
    rwa [endAddress] at bound

/-- The linked replay reaches the real coordinator yield and restores
its output memory from the virtual checkpoint's store trace. -/
theorem expanderCoordinator_replayRouted (D q K n m T slots bits capacity pc : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (childBefore : ArithmeticState) (log : List (Bool × ℕ))
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).replay + expanderPrepareReplayCode.length)
    (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hTrace : ChildStoreTrace childBefore log (activeChildState s.machine pc))
    (hNat : ∀ a ≤ 3 * capacity, s.machine.nm a = childBefore.nm a)
    (hReal : ∀ a ≤ 3 * capacity, s.machine.rm a = childBefore.rm a)
    (hOutput : (activeChildState s.machine pc).nm 0 ≤ capacity)
    (hStride : 0 < s.machine.nr 41) (hEnd : s.machine.nr 40 = s.machine.nr 35 + log.length * s.machine.nr 41)
    (hLog : ∀ i (hi : i < log.length), s.machine.nm (s.machine.nr 35 + i * s.machine.nr 41) = encodeLoggedStore log[i])
    (hStart : s.machine.nr 56 ≤ s.machine.nr 35) (hCap : s.machine.nr 36 = 2 * (3 * capacity) + 1)
    (hDecode : s.machine.nr 37 = bits) (hBits : 3 * capacity < 2 ^ bits)
    (hRegion : 3 * capacity < s.machine.nr 56) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    ∃ ticks ≤ 1 + log.length * (26 + bits * (11 + 4 * bits) + 4 * s.machine.nr 2),
      let t := ((routed^[ticks]) (s, tapes)).1
      ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.publication ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      readOutput t.machine = readOutput (activeChildState s.machine pc) ∧
      (∀ a ≤ 3 * capacity, t.machine.nm a = (activeChildState s.machine pc).nm a ∧
        t.machine.rm a = (activeChildState s.machine pc).rm a) ∧
      (∀ a > 3 * capacity, t.machine.nm a = s.machine.nm a ∧ t.machine.rm a = s.machine.rm a) ∧
      (∀ j ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 32, 33, 35] : List ℕ),
        t.machine.nr j = s.machine.nr j) ∧
      (∀ current, activeChildState t.machine current = activeChildState s.machine current) ∧
      ∀ i < ticks, (((routed^[i]) (s, tapes)).1.machine.pc) < A.publication + 1 := by
  let A := expanderCoordinatorAddresses D q K
  let P := expanderCoordinatorProgram D q K
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  obtain ⟨front, rest, hFront, hCode⟩ := expanderCoordinator_replayLayout D q K
  change front.length = A.replay at hFront
  let pre := front ++ expanderCoreAt A.replay expanderPrepareReplayCode
  have preLen : pre.length = A.replay + expanderPrepareReplayCode.length := by
    simp only [pre, expanderCoreAt, List.length_append, List.length_map, hFront]
  have hMount : P = embedCoreBlock pre expanderOutputLogCode (.yield :: rest) := by
    change expanderCoordinatorProgram D q K = _
    rw [hCode]
    unfold embedCoreBlock
    rw [preLen]
    simp only [pre, expanderCoreAt, List.append_assoc] <;> rfl
  let raw := {s with machine := {s.machine with pc := 0}}
  have hShift : {raw with machine := shiftPC pre.length raw.machine} = s := by
    change s.machine.pc = A.replay + expanderPrepareReplayCode.length at hPC
    simp only [raw, shiftPC, Nat.add_zero, preLen, ← hPC]
  let pad : OnlineProgram := List.replicate pre.length (.core .halt)
  let body := expanderCoreAt pre.length expanderOutputLogCode ++ [.yield]
  let short := pad ++ body
  have padLen : pad.length = pre.length := List.length_replicate
  have hShort : embedCoreBlock pad expanderOutputLogCode [.yield] = short := by
    simp only [embedCoreBlock, short, body, expanderCoreAt, padLen, List.append_assoc]
  have hFull : P = pre ++ body ++ rest := by
    rw [hMount]
    simp only [embedCoreBlock, body, expanderCoreAt, List.cons_append, List.nil_append, List.append_assoc]
  obtain ⟨ticks, cost, rawRun⟩ := expanderReplayPublish_ready pad [] n m T bits capacity pc eps G S
    tape raw childBefore log rfl hLive hDone hTrace hNat hReal hOutput hStride hEnd hLog hStart hCap
    hDecode hBits hRegion
  dsimp only at rawRun
  rw [hShort, padLen, hShift] at rawRun
  obtain ⟨outPC, outLive, state, output, copied, outside, regs, view⟩ := rawRun
  have count := congrArg (fun u : InteractionState => u.history.2.2.length) state
  have route := expander_routed_no_draw slots short n m T eps G S s tapes ticks count
  let advance (R : OnlineProgram) u x := onlineStep R n m 0 T eps G true S (fun _ => x) u
  let routed (R : OnlineProgram) := optionalSchedulerDraw (schedulerDrawStates R) (advance R)
    (fun u => popActivationTape (schedulerActiveSlot slots u))
  have shortDone : (((routed short)^[ticks]) (s, tapes)).1.done = false := by
    rw [show (routed short)^[ticks] (s, tapes) = _ from route]
    exact (congrArg InteractionState.done state).trans hDone
  have shortLive : (((routed short)^[ticks]) (s, tapes)).1.machine.halted = false := by
    rw [show (routed short)^[ticks] (s, tapes) = _ from route]
    exact outLive
  obtain ⟨same, inside⟩ := expanderRouted_interval pre body rest slots n m T ticks eps G true S
    (s, tapes) shortDone shortLive
  have compare (i : ℕ) (hi : i ≤ ticks) :
      ((routed P)^[i]) (s, tapes) = ((routed short)^[i]) (s, tapes) := by
    rw [hFull]
    exact same i hi
  refine ⟨ticks, cost, ?_⟩
  dsimp only at route ⊢
  rw [show (routed P)^[ticks] (s, tapes) = _ from compare ticks le_rfl, route]
  have hPublication : A.publication = pre.length + 42 := by
    rw [preLen]
    unfold A expanderCoordinatorAddresses
    rfl
  refine ⟨rfl, outPC.trans hPublication.symm, outLive, state, output, copied, outside, regs, view, ?_⟩
  intro i hi
  change (((routed P)^[i]) (s, tapes)).1.machine.pc < A.publication + 1
  rw [compare i hi.le, hPublication]
  have hBody : body.length = 43 := rfl
  simpa only [hBody, Nat.add_assoc] using (inside i hi).2

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Replay a complete child activation from the coordinator entry. The
store log is based at record zero and the outer output region matches
the child's state before this activation. -/
theorem expanderCoordinator_replayCheckpoint (D q K n m T slots pc : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (before childBefore : ArithmeticState) (log : List (Bool × ℕ))
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).replay)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (hSegment : ChildLogSegment before s.machine log)
    (bitBefore : s.machine.nr 2 = before.nr 2)
    (baseBefore : s.machine.nr 56 = before.nr 56)
    (hLogStart : before.nr 40 = ledgerLogAddress (before.nr 2) (before.nr 56) 0)
    (hConfigured : ChildLogConfigured s.machine)
    (hTrace : ChildStoreTrace childBefore log (activeChildState s.machine pc))
    (hNat : ∀ a ≤ 3 * s.machine.nr 61, s.machine.nm a = childBefore.nm a)
    (hReal : ∀ a ≤ 3 * s.machine.nr 61, s.machine.rm a = childBefore.rm a)
    (hOutput : (activeChildState s.machine pc).nm 0 ≤ s.machine.nr 61)
    (hCapacity : 3 * s.machine.nr 61 < 2 ^ (s.machine.nr 2 + 2))
    (hRegion : 3 * s.machine.nr 61 < s.machine.nr 56) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let bits := s.machine.nr 2
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    ∃ ticks ≤ (4 * bits + 16) + (1 + log.length * (26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits)),
      let t := ((routed^[ticks]) (s, tapes)).1
      ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.publication ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      readOutput t.machine = readOutput (activeChildState s.machine pc) ∧
      (∀ a ≤ 3 * s.machine.nr 61, t.machine.nm a = (activeChildState s.machine pc).nm a ∧
        t.machine.rm a = (activeChildState s.machine pc).rm a) ∧
      (∀ a > 3 * s.machine.nr 61, t.machine.nm a = s.machine.nm a ∧ t.machine.rm a = s.machine.rm a) ∧
      (∀ current, activeChildState t.machine current = activeChildState s.machine current) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ j = 41 ∨ j = 54 ∨ 56 ≤ j ∧ j < 64 →
        t.machine.nr j = s.machine.nr j) ∧
      ∀ i < ticks, ((routed^[i]) (s, tapes)).1.machine.pc < A.publication + 1 := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let prepareTicks := 4 * s.machine.nr 2 + 16
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun u => popActivationTape (schedulerActiveSlot slots u))
  let ready := (routed^[prepareTicks] (s, tapes)).1
  obtain ⟨sameTape, readyPC, readyLive, readyState, logBase, cap, decode, logEnd, stride, base,
    slot, bits, nm, rm, registers, view, prepareRange⟩ := expanderCoordinator_prepareRouted D q K n m T slots eps G S s tapes
      hPC hDone hLive
  change ready.machine.nr 2 = s.machine.nr 2 at bits
  change ready.machine.nr 56 = s.machine.nr 56 at base
  change ready.machine.nm = s.machine.nm at nm
  change ready.machine.rm = s.machine.rm at rm
  change ready = {s with machine := ready.machine, work := s.work + prepareTicks} at readyState
  change ∀ i, activeChildState ready.machine i = activeChildState s.machine i at view
  have readySegment : ChildLogSegment before ready.machine log := by
    obtain ⟨first, hFirst, hLast, cells⟩ := hSegment
    exact ⟨first, hFirst, logEnd.trans hLast, by simpa only [nm] using cells⟩
  -- The log checker only uses the protected bit count and arena address.
  have cursor : ready.machine.nr 35 = before.nr 40 := by
    rw [hLogStart, ← bitBefore, ← baseBefore]
    exact logBase
  change ready.machine.nr 41 = s.machine.nr 41 at stride
  have hReadyLog : ChildLogConfigured ready.machine := by
    obtain ⟨start, atStart⟩ := hConfigured.cursor
    refine ⟨?_, ?_, ⟨start, ?_⟩⟩
    · rw [show ready.machine.nr 1 = s.machine.nr 1 from slot]
      exact hConfigured.active
    · rw [stride, bits]
      exact hConfigured.stride
    · rw [show ready.machine.nr 40 = s.machine.nr 40 from logEnd, bits, base]
      exact atStart
  obtain ⟨endAddress, hStart, hCells⟩ :=
    expanderReplayLog_ready before ready.machine log readySegment (bits.trans bitBefore)
      (base.trans baseBefore) cursor hReadyLog
  have hReadyDone := (congrArg InteractionState.done readyState).trans hDone
  have hStride : 0 < ready.machine.nr 41 := by rw [hReadyLog.stride]; positivity
  obtain ⟨replayTicks, replayCost, replay⟩ := expanderCoordinator_replayRouted D q K n m T slots
    (s.machine.nr 2 + 2) (s.machine.nr 61) pc eps G S ready tapes childBefore log
    readyPC readyLive hReadyDone (by rwa [view pc]) (by simpa only [nm]) (by simpa only [rm])
    (by rwa [view pc]) hStride endAddress hCells hStart cap decode hCapacity (by rwa [base])
  refine ⟨replayTicks + prepareTicks, ?_, ?_⟩
  · change replayTicks + prepareTicks ≤ _
    rw [bits] at replayCost
    omega
  · dsimp only
    rw [Function.iterate_add_apply]
    change (routed^[replayTicks] (routed^[prepareTicks] (s, tapes))).2 = _ ∧ _
    have mounted : routed^[prepareTicks] (s, tapes) = (ready, tapes) := Prod.ext rfl sameTape
    rw [mounted]
    obtain ⟨outTape, outPC, outLive, outState, output, copied, outside, outRegs, outView, replayRange⟩ := replay
    refine ⟨outTape, outPC, outLive, ?_, output.trans (congrArg readOutput (view pc)), ?_, ?_, ?_, ?_, ?_⟩
    · let out := (routed^[replayTicks] (ready, tapes)).1
      refine outState.trans ?_
      have shift := congrArg (fun u : InteractionState =>
        {u with machine := out.machine, work := u.work + replayTicks}) readyState
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using shift
    · intro i hi
      simpa only [view pc] using copied i hi
    · intro i hi
      exact ⟨(outside i hi).1.trans (congrFun nm i), (outside i hi).2.trans (congrFun rm i)⟩
    · intro i
      exact (outView i).trans (view i)
    · intro j hj
      exact (outRegs j (by simp; omega)).trans (registers j (by simp; omega))
    · intro i hi
      change (routed^[i] (s, tapes)).1.machine.pc < A.publication + 1
      by_cases before : i < prepareTicks
      · have upper : A.publication = A.replay + expanderPrepareReplayCode.length + 42 := by
          unfold A expanderCoordinatorAddresses
          rfl
        have hRange : (routed^[i] (s, tapes)).1.machine.pc < A.replay + expanderPrepareReplayCode.length :=
          prepareRange i before
        omega
      · let j := i - prepareTicks
        have sums : i = j + prepareTicks := by dsimp only [j]; omega
        have hJ : j < replayTicks := by omega
        rw [sums, Function.iterate_add_apply, mounted]
        exact replayRange j hJ

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Once dispatch chooses replay, copy the continued child's pending
snapshot to the real public output buffer. Reuse the complete log replay
and the existing equality between a private yield and its paused view. -/
theorem expanderCoordinator_replayContinued (D q K n m T slots cT : ℕ) (eps eta : ℝ)
    (G birth : Graph) (S : Strategy) (child : OnlineProgram) (tape : BucketTape)
    (tapes : Fin (slots + 1) → BucketTape) (s v : InteractionState)
    (mounted childBefore : ArithmeticState) (stores : List (Bool × ℕ))
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).replay)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (vDone : v.done = false) (vLive : v.machine.halted = false)
    (vYield : child[v.machine.pc]? = some .yield)
    (hView : activeChildState s.machine (v.machine.pc + 1) =
      (pausedYield child n birth.length 0 cT eta birth true tape v).machine)
    (hLog : ChildLogConfigured s.machine)
    (hBitsBefore : s.machine.nr 2 = mounted.nr 2)
    (hBaseBefore : s.machine.nr 56 = mounted.nr 56)
    (hSegment : ChildLogSegment mounted s.machine stores)
    (hStart : mounted.nr 40 = ledgerLogAddress (mounted.nr 2) (mounted.nr 56) 0)
    (hTrace : ChildStoreTrace childBefore stores v.machine)
    (hLow : ∀ i ≤ 3 * s.machine.nr 61, s.machine.nm i = childBefore.nm i ∧ s.machine.rm i = childBefore.rm i)
    (hCount : (readOutput v.machine).length ≤ s.machine.nr 61)
    (hBits : 3 * s.machine.nr 61 < 2 ^ (s.machine.nr 2 + 2))
    (hBase : 3 * s.machine.nr 61 < s.machine.nr 56) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    ∃ ticks ≤ (4 * s.machine.nr 2 + 16) +
        (1 + stores.length * (26 + (s.machine.nr 2 + 2) * (11 + 4 * (s.machine.nr 2 + 2)) + 4 * s.machine.nr 2)),
      let t := ((routed^[ticks]) (s, tapes)).1
      ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.publication ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      readOutput t.machine = readOutput v.machine ∧
      (∀ i ≤ 3 * s.machine.nr 61, t.machine.nm i = v.machine.nm i ∧ t.machine.rm i = v.machine.rm i) ∧
      (activeChildState t.machine (v.machine.pc + 1) =
        (pausedYield child n birth.length 0 cT eta birth true tape v).machine) ∧
      (∀ i > 3 * s.machine.nr 61, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ j = 41 ∨ j = 54 ∨ 56 ≤ j ∧ j < 64 →
        t.machine.nr j = s.machine.nr j) ∧
      ∀ i < ticks, ((routed^[i]) (s, tapes)).1.machine.pc < A.publication + 1 := by
  obtain ⟨trace, output⟩ := expanderCheckpointView_replay child n birth.length 0 cT eta birth true tape
    v s.machine childBefore stores vDone vLive vYield hView hTrace
  have count : (activeChildState s.machine (v.machine.pc + 1)).nm 0 ≤ s.machine.nr 61 := by
    rw [← output] at hCount
    simpa only [readOutput, List.length_map, List.length_range] using hCount
  obtain ⟨ticks, time, tapesAfter, pc, live, state, exactOutput, low, outside, view, regs, within⟩ :=
    expanderCoordinator_replayCheckpoint D q K n m T slots (v.machine.pc + 1) eps G S s tapes
      mounted childBefore stores hPC hDone hLive hSegment hBitsBefore hBaseBefore hStart hLog trace
      (fun i hi => (hLow i hi).1) (fun i hi => (hLow i hi).2) count hBits hBase
  refine ⟨ticks, time, tapesAfter, pc, live, state, exactOutput.trans output, ?_, (view _).trans hView,
    outside, regs, within⟩
  have memory := expanderPrivateCheckpoint_memory child n birth.length 0 cT eta birth true tape
    v vDone vLive vYield
  simpa only [hView, memory] using low

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLogConfigured_afterChild {before after : ArithmeticState} {log : List (Bool × ℕ)}
    (hBefore : ChildLogConfigured before) (frame : ChildRunFrame before after)
    (segment : ChildLogSegment before after log) : ChildLogConfigured after := by
  have slot := frame.control 1 (by decide)
  have bits := frame.control 2 (by decide)
  have floor := frame.control 56 (by decide)
  have stride := frame.control 41 (by decide)
  obtain ⟨first, _, endpoint, _⟩ := segment
  refine ⟨?_, ?_, ⟨first + log.length, ?_⟩⟩
  · rw [slot]
    exact hBefore.active
  · rw [stride, bits]
    exact hBefore.stride
  · simpa only [bits, floor] using endpoint

theorem expanderReplayCapacity (m capacity : ℕ) (hCap : capacity ≤ m) :
    3 * capacity < 2 ^ (capacityBits (max 2 m) + 2) := by
  have hBits := capacity_lt_two_pow_bits (max 2 m)
  have lt : capacity < 2 ^ capacityBits (max 2 m) := hCap.trans_lt ((le_max_right 2 m).trans_lt hBits)
  rw [pow_add]
  norm_num
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The next output is already computed by the active child. This
passage only restores the coordinator's public buffer from the log. -/
theorem expanderLoop_replay (x : ExpanderLoopInput) (tapes : x.Tapes)
    (tick firstWork id mountedAt dispatchTicks : ℕ)
    (p q : ExpanderLoopPhase x) (stores : List (Bool × ℕ))
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (activation : ExpanderLoopActivation x tapes tick id p q mountedAt stores)
    (decision : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1))
    (hKeep : ¬ q.retires (x.run tapes q.callbackTick).1)
    (hOutput : (readOutput (q.child tapes).machine).length ≤ q.birth.length) :
    ∃ replayTicks,
      let start := q.callbackTick + dispatchTicks
      let s := (x.run tapes start).1
      let finish := start + replayTicks
      let t := (x.run tapes finish).1
      t.machine.pc = x.addresses.publication ∧ t.machine.halted = false ∧ t.done = false ∧
      t.G = (x.run tapes (tick + 1)).1.G ∧ t.outputs = (x.run tapes (tick + 1)).1.outputs ∧
      readOutput t.machine = readOutput (q.child tapes).machine ∧
      (∀ i ≤ 3 * q.birth.length,
        t.machine.nm i = (q.child tapes).machine.nm i ∧ t.machine.rm i = (q.child tapes).machine.rm i) ∧
      (activeChildState t.machine ((q.child tapes).machine.pc + 1) = (q.paused tapes).machine) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ j = 41 ∨ j = 54 ∨ 56 ≤ j ∧ j < 64 →
        t.machine.nr j = (x.run tapes start).1.machine.nr j) ∧
      (x.run tapes finish).2 = (x.run tapes start).2 ∧
      t.history.2.2 = s.history.2.2 ∧
      (∀ i > 3 * q.birth.length, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ i < replayTicks, (x.run tapes (start + i)).1.machine.pc < x.addresses.publication + 1) ∧
      t.work = (x.run tapes start).1.work + replayTicks ∧
      replayTicks ≤ (4 * x.bits + 16) +
        (1 + stores.length * (26 + (x.bits + 2) * (11 + 4 * (x.bits + 2)) + 4 * x.bits)) := by
  let old := (x.run tapes tick).1
  let mounted := (x.run tapes mountedAt).1
  let callback := (x.run tapes q.callbackTick).1
  let start := q.callbackTick + dispatchTicks
  let s := (x.run tapes start).1
  let v := q.child tapes
  let prev := p.child tapes
  let ch := p.childStep tapes prev
  have ctl (j : ℕ) (h : j = 1 ∨ j = 2 ∨ j = 41 ∨ j = 56 ∨ j = 61) :
      s.machine.nr j = mounted.machine.nr j :=
    (decision.registers j (by omega) (by omega) (by omega)).trans (activation.runFrame.control j (by omega))
  have cap : s.machine.nr 61 = q.birth.length := by
    rw [ctl 61 (by decide), activation.registers 61 (by decide), ready.capacity, activation.birth]
  have bits : s.machine.nr 2 = x.bits := by
    rw [ctl 2 (by decide), activation.registers 2 (by decide)]
    exact ready.bits
  have base : s.machine.nr 56 = old.machine.nr 56 :=
    (ctl 56 (by decide)).trans (activation.registers 56 (by decide))
  have view : activeChildState s.machine (v.machine.pc + 1) = (q.paused tapes).machine :=
    (decision.view _).trans activation.view
  have log : ChildLogSegment mounted.machine s.machine stores := by
    obtain ⟨i, first, last, cells⟩ := activation.log
    refine ⟨i, first, (decision.registers 40 (by decide) (by decide) (by decide)).trans last,
      ?_⟩
    intro j
    change (x.run tapes (q.callbackTick + dispatchTicks)).1.machine.nm _ = _
    rw [decision.nat]
    exact cells j
  have config : ChildLogConfigured s.machine := by
    have h := expanderLogConfigured_afterChild activation.configured activation.runFrame activation.log
    refine ⟨?_, ?_, ?_⟩
    · rw [decision.registers 1 (by decide) (by decide) (by decide)]
      exact h.active
    · rw [decision.registers 41 (by decide) (by decide) (by decide),
        decision.registers 2 (by decide) (by decide) (by decide)]
      exact h.stride
    · rw [decision.registers 40 (by decide) (by decide) (by decide),
        decision.registers 2 (by decide) (by decide) (by decide),
        decision.registers 56 (by decide) (by decide) (by decide)]
      exact h.cursor
  have resume := onlineStep_eq_resume_pausedYield (P := p.program) (n := x.n) (m := p.birth.length)
    (b := 0) (T := p.birth.length) (ε := x.eta) (G := p.birth) (dec := true) (ω := tapes p.slot)
    (S := p.response tapes) ready.childOpen ready.childLive ready.childYield
  have chMachine : ch.machine = {prev.machine with pc := prev.machine.pc + 1} := by
    change resumeYield x.n p.birth.length 0 p.birth.length true (p.paused tapes)
      (p.response tapes (p.paused tapes).history) = ch at resume
    rw [← resume]
    exact (resumeYield_no_charge x.n p.birth.length 0 p.birth.length true (p.paused tapes)
      (p.response tapes (p.paused tapes).history)).2.2.2.trans
      (expanderPrivateCheckpoint_memory p.program x.n p.birth.length 0 p.birth.length x.eta p.birth
        true (tapes p.slot) prev ready.childOpen ready.childLive ready.childYield)
  have low (i : ℕ) (hi : i ≤ 3 * s.machine.nr 61) :
      s.machine.nm i = ch.machine.nm i ∧ s.machine.rm i = ch.machine.rm i := by
    rw [cap, activation.birth] at hi
    have floor : i < mounted.machine.nr 56 := by
      rw [activation.registers 56 (by decide)]
      change i < old.machine.nr 56
      have sep := ready.outputSep
      have room := ready.room
      change 3 * p.birth.length < old.machine.nr 19 at sep
      change old.machine.nr 19 + 2 ≤ old.machine.nr 56 at room
      omega
    have inOutput : i < old.machine.nr 19 := hi.trans_lt ready.outputSep
    rw [chMachine]
    exact ⟨(congrFun decision.nat i).trans ((activation.runFrame.natCell i floor).trans
        ((activation.natPrefix i inOutput).trans (ready.outputCells i hi).1)),
      (congrFun decision.real i).trans ((activation.runFrame.realCell i floor).trans
        ((congrFun activation.realPrefix i).trans (ready.outputCells i hi).2))⟩
  have fits : 3 * s.machine.nr 61 < 2 ^ (s.machine.nr 2 + 2) := by
    rw [cap, bits, activation.birth]
    exact expanderReplayCapacity x.m p.birth.length ready.birthCapacity
  have room : 3 * s.machine.nr 61 < s.machine.nr 56 := by
    rw [cap, base, activation.birth]
    have hp := ready.outputSep
    have hr := ready.room
    change 3 * p.birth.length < old.machine.nr 19 at hp
    change old.machine.nr 19 + 2 ≤ old.machine.nr 56 at hr
    omega
  have opened : s.done = false := (congrArg InteractionState.done decision.state).trans activation.openState
  obtain ⟨replayTicks, replayBound, sameTape, pc, live, state, output, copied, savedView, outside, regs, range⟩ :=
    expanderCoordinator_replayContinued x.D x.q x.strength x.n x.m x.T x.slots q.birth.length
      x.eps x.eta x.graph q.birth x.strategy q.program (tapes q.slot) (x.run tapes start).2 s v
      mounted.machine ch.machine stores (decision.replay hKeep) opened decision.live
      activation.childDone activation.childLive activation.childYield view config
      (ctl 2 (by decide)) (ctl 56 (by decide)) log activation.logZero activation.storeTrace low
      (by rwa [cap]) fits room
  refine ⟨replayTicks, ?_⟩
  dsimp only
  rw [x.run_add tapes start replayTicks]
  have history := congrArg (fun z : InteractionState => z.history.2.2) state
  refine ⟨pc, live, (congrArg InteractionState.done state).trans opened, ?_, ?_, output,
    ?_, savedView, regs, sameTape, history,
    ?_, ?_, congrArg InteractionState.work state, ?_⟩
  · have afterReplay := congrArg InteractionState.G state
    have afterDispatch := congrArg InteractionState.G decision.state
    exact afterReplay.trans (afterDispatch.trans activation.graph)
  · have afterReplay := congrArg InteractionState.outputs state
    have afterDispatch := congrArg InteractionState.outputs decision.state
    exact afterReplay.trans (afterDispatch.trans activation.outputs)
  · intro i hi
    exact copied i (by rwa [cap])
  · intro i hi
    exact outside i (by rwa [cap])
  · intro i hi
    rw [x.run_add tapes start i]
    exact range i hi
  · rwa [bits] at replayBound

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderLoopPhase.childVisible {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (opened : (p.child tapes).done = false) (live : (p.child tapes).machine.halted = false)
    (yielded : p.program[(p.child tapes).machine.pc]? = some .yield) :
    ∀ i < (p.paused tapes).history.2.2.length, tapes p.slot i = replayTape (p.paused tapes).history i := by
  have pausedDraws : (p.paused tapes).history.2.2 = (p.child tapes).history.2.2 :=
    (pausedYield_visible_frame (P := p.program) (n := x.n) (m := p.birth.length) (b := 0)
      (T := p.birth.length) (ε := x.eta) (G := p.birth) (dec := true) (ω := tapes p.slot)
      opened live yielded).2.2.2.2
  cases mode : p.sampled
  · have draws := congrArg (fun s : InteractionState => s.history.2.2) (p.exactRun tapes mode p.childTick)
    exact expanderChildReplayTape exactStorageOnlineProgram x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.childTick (p.paused tapes).history
      (pausedDraws.trans draws)
  · have draws := congrArg (fun s : InteractionState => s.history.2.2) (p.sampledRun tapes mode p.childTick)
    exact expanderChildReplayTape (sampledRefreshProgram x.childStrength) x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.childTick (p.paused tapes).history
      (pausedDraws.trans draws)

theorem ExpanderLoopPhase.callback_count_one {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (tick : ℕ)
    (address : (x.run tapes tick).1.machine.pc = x.addresses.publication)
    (slot : schedulerActiveSlot x.slots (x.run tapes tick).1 = p.slot) :
    (p.trace tapes (tick + 1)).1.2 p.slot = (p.trace tapes tick).1.2 p.slot + 1 := by
  classical
  have h := expanderDeliveryTrace_count x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy
    tapes p.slot tick 1
  dsimp only at h
  let hit i := (x.run tapes (tick + i)).1.machine.pc = x.addresses.publication ∧
    schedulerActiveSlot x.slots (x.run tapes (tick + i)).1 = p.slot
  change (p.trace tapes (tick + 1)).1.2 p.slot = (p.trace tapes tick).1.2 p.slot +
    ((List.range 1).filter fun i => decide (hit i)).length at h
  have atZero : hit 0 := by dsimp only [hit]; rw [Nat.add_zero]; exact ⟨address, slot⟩
  simpa only [List.range_one, List.filter_cons, atZero, decide_true, if_true,
    List.filter_nil, List.length_singleton] using h

/-- The slot's ordinal advances at the actual publication. No earlier
state in the passage can publish because the output prefix is unchanged. -/
theorem expanderLoop_nextOrdinal {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted replayStart finish : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (activation : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (replay : ExpanderLoopReplayed x tapes tick replayStart finish q)
    (hTime : tick + 1 ≤ finish)
    (slot : schedulerActiveSlot x.slots (x.run tapes finish).1 = q.slot) :
    (q.trace tapes (finish + 1)).1.2 q.slot = childYieldCount (q.paused tapes).history := by
  have old : (q.trace tapes (tick + 1)).1.2 q.slot = childYieldCount (p.paused tapes).history := by
    unfold ExpanderLoopPhase.trace
    rw [activation.slot]
    exact ready.callbackCount
  have noBefore := q.callback_count_preserved tapes (tick + 1) (finish - (tick + 1))
    (fun i hi => x.noPublicBefore tapes (tick + 1) finish replay.outputs replay.opened replay.live _
      (Nat.le_add_right _ _) (by omega))
  rw [Nat.add_sub_of_le hTime] at noBefore
  have one := q.callback_count_one tapes finish replay.pc slot
  have prev := expanderPausedOrdinal p.program x.n p.birth.length p.birth.length x.eta
    p.birth (tapes p.slot) (p.child tapes) ready.childOpen ready.childLive ready.childYield ready.transcript
  have next := expanderPausedOrdinal q.program x.n q.birth.length q.birth.length x.eta
    q.birth (tapes q.slot) (q.child tapes) activation.childDone activation.childLive
    activation.childYield activation.transcript
  change childYieldCount (p.paused tapes).history = _ at prev
  change childYieldCount (q.paused tapes).history = _ at next
  rw [one, noBefore, old, next, activation.childOutput, prev]

theorem expanderLoop_continueArrays {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)} (ready : ExpanderLoopReady x tapes tick firstWork p)
    (activation : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (decision : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1))
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q) :
    ChildInputArrays (x.run tapes finish).1.machine x.n q.birth.length x.eta q.birth q.prior := by
  let before := (x.run tapes q.callbackTick).1.machine
  let after := (x.run tapes finish).1.machine
  have ctl (j : ℕ) (hj : 17 ≤ j ∧ j ≤ 24 ∨ j = 56) : after.nr j = before.nr j :=
    (replay.fields j (by omega)).trans (decision.registers j (by omega) (by omega) (by omega))
  have outside (j : ℕ) (hj : 17 ≤ j) (hj' : j ≤ 20) : 3 * q.birth.length < before.nr j := by
    rw [show before.nr j = (x.run tapes mounted).1.machine.nr j from activation.runFrame.control j (by omega),
      activation.registers j (by simp; omega), activation.birth]
    exact ready.inputOutside j hj hj'
  have transfer {α : Type} {old new : ℕ → α} {j : ℕ} {values : List α}
      (lo : 17 ≤ j) (hi : j ≤ 20) (h : ChildArray old (before.nr j) (before.nr (j+4)) values)
      (hm : ∀ i > 3 * q.birth.length, new i = old i) :
      ChildArray new (after.nr j) (after.nr (j+4)) values := by
    rw [ctl j (by omega), ctl (j+4) (by omega)]
    exact ⟨h.length_eq, fun i hIndex => (hm _ (by have := outside j lo hi; omega)).trans (h.cells i hIndex)⟩
  have hn i (hi : 3 * q.birth.length < i) : after.nm i = before.nm i :=
    (replay.outside i hi).1.trans (congrFun decision.nat i)
  have hr i (hi : 3 * q.birth.length < i) : after.rm i = before.rm i :=
    (replay.outside i hi).2.trans (congrFun decision.real i)
  let a := activation.childInput
  refine ⟨transfer (by decide) (by decide) a.initN hn, transfer (by decide) (by decide) a.initR hr,
    transfer (by decide) (by decide) a.updateN hn, transfer (by decide) (by decide) a.updateR hr, ?_⟩
  intro j hj hj'
  rw [ctl j (by omega), ctl (j+4) (by omega), ctl 56 (by omega)]
  exact a.reserved j hj hj'

theorem expanderLoop_continueDraws {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)} (ready : ExpanderLoopReady x tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (activation : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (decision : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1))
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q) :
    (q.trace tapes finish).2 q.slot = (q.child tapes).history.2.2.length := by
  have count := q.read_owned tapes mounted q.callbackTick activation.activation activation.owned
  have before : (q.trace tapes mounted).2 q.slot = (p.child tapes).history.2.2.length := by
    have same := q.read_preserved tapes tick (mounted - tick) (by
      rw [Nat.add_sub_of_le (Nat.le_of_succ_le activation.earlier), activation.preDraws, deletion.draws])
    rw [Nat.add_sub_of_le (Nat.le_of_succ_le activation.earlier)] at same
    rw [same, activation.slot]
    exact ready.readCount
  have after : (q.trace tapes finish).2 = (q.trace tapes q.callbackTick).2 := by
    have time := (Nat.le_add_right q.callbackTick dispatchTicks).trans replay.afterReplay
    have same := q.read_preserved tapes q.callbackTick (finish - q.callbackTick) (by
      rw [Nat.add_sub_of_le time, replay.drawsAfter]
      have length := congrArg (fun z : InteractionState => z.history.2.2.length) decision.state
      exact length)
    rwa [Nat.add_sub_of_le time] at same
  rw [after]
  have childDrawBalance := activation.drawBalance
  omega

theorem expanderLoop_continueReady {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (activation : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (decision : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1))
    (dispatchTape : (x.run tapes (q.callbackTick + dispatchTicks)).2 = (x.run tapes q.callbackTick).2)
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q)
    (observed : ExpanderContinuedObservations x tapes finish firstWork q) :
    ExpanderLoopReady x tapes finish firstWork q := by
  have registers (j : ℕ)
      (h : j ∈ ([1, 2, 17, 18, 19, 20, 21, 22, 56, 57, 61, 62] : List ℕ)) :
      (x.run tapes finish).1.machine.nr j = (x.run tapes tick).1.machine.nr j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact (replay.fields j (by omega)).trans
      ((decision.registers j (by omega) (by omega) (by omega)).trans
        ((activation.runFrame.control j (by omega)).trans (activation.registers j (by simp; omega))))
  have slotReg : (x.run tapes q.callbackTick).1.machine.nr 1 = q.slot.val :=
    (activation.runFrame.control 1 (by decide)).trans
      ((activation.registers 1 (by decide)).trans (ready.slot.trans (congrArg Fin.val activation.slot).symm))
  have saved : (x.run tapes finish).1.machine.nr 54 =
      schedulerChildEntry q.entry q.program ((q.child tapes).machine.pc + 1) :=
    (replay.fields 54 (by decide)).trans
      ((decision.registers 54 (by decide) (by decide) (by decide)).trans activation.saved)
  have member : (x.run tapes finish).1.machine.nr 54 ∈ expanderCoordinatorTargets x.D x.q x.strength := by
    rw [saved]
    cases mode : q.sampled
    · simpa only [ExpanderLoopPhase.entry, ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using
        expanderExact_savedTarget x.D x.q x.strength (q.child tapes).machine.pc
          (by simpa only [ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using activation.childYield)
    · simpa only [ExpanderLoopPhase.entry, ExpanderLoopPhase.program, mode, if_true] using
        expanderSampled_savedTarget x.D x.q x.strength (q.child tapes).machine.pc
          (by simpa only [ExpanderLoopPhase.program, mode, if_true] using activation.childYield)
  refine
    { pc := replay.pc
      openState := replay.opened
      live := replay.live
      valid := replay.graph.symm ▸ deletion.valid
      updates := ?_
      first := Or.inl (replay.outputs.symm ▸ deletion.first)
      init := ready.init
      previous := ?_
      current := observed.frame
      birthValid := activation.birth.symm ▸ ready.birthValid
      birthUnit := activation.birth.symm ▸ ready.birthUnit
      birthInputs := activation.birth.symm ▸ ready.birthInputs
      birthCapacity := activation.birth.symm ▸ ready.birthCapacity
      birthObserved := ?_
      childOpen := activation.childDone
      childLive := activation.childLive
      childYield := activation.childYield
      childGraph := activation.childGraph.trans replay.graph.symm
      childDeletions := ?_
      transcript := activation.transcript
      readPrefix := q.childVisible tapes activation.childDone activation.childLive activation.childYield
      callbackBefore := (Nat.le_add_right _ _).trans replay.afterReplay
      callbackAddress := activation.pc
      callbackSlot := ?_
      callbackCount := ?_
      readCount := observed.draws
      unread := ?_
      slot := (registers 1 (by decide)).trans (ready.slot.trans (congrArg Fin.val activation.slot).symm)
      activeSlot := activation.slot.symm ▸ ready.activeSlot
      bits := (registers 2 (by decide)).trans ready.bits
      capacity := (registers 61 (by decide)).trans (ready.capacity.trans (congrArg List.length activation.birth).symm)
      labels := (registers 62 (by decide)).trans ready.labels
      input := observed.arrays
      inputOutside := ?_
      inputSep := ?_
      outputSep := ?_
      room := ?_
      saved := saved
      savedMember := member
      virtual := replay.virtual
      outputCells := replay.cells }
  · rw [replay.graph, replay.outputs, deletion.output, List.length_append, List.length_singleton]
    have before := ready.updates
    have smaller := deletion.size
    omega
  · intro j o found
    rw [replay.outputs] at found
    exact deletion.history j o found
  · intro sampled
    rw [activation.slot, activation.birth]
    exact ready.birthObserved (activation.mode.symm.trans sampled)
  · rw [activation.childOutput, activation.childGraph, activation.birth]
    have balance := ready.childDeletions
    have smaller := deletion.size
    rw [ready.childGraph] at balance
    omega
  · unfold schedulerActiveSlot
    rw [slotReg, dif_pos q.slot.isLt]
  · have finishSlot : schedulerActiveSlot x.slots (x.run tapes finish).1 = q.slot := by
      unfold schedulerActiveSlot
      rw [registers 1 (by decide), ready.slot, activation.slot, dif_pos p.slot.isLt]
    exact expanderLoop_nextOrdinal ready activation replay
      (activation.earlier.trans (activation.activation.trans
        ((Nat.le_add_right _ _).trans replay.afterReplay))) finishSlot
  · rw [replay.tapesAfter, dispatchTape, activation.remaining, ← activation.slot, Function.update_self]
  · intro j lo hi
    rw [registers j (by simp; omega), activation.birth]
    exact ready.inputOutside j lo hi
  · rw [registers 17 (by decide), registers 21 (by decide), registers 19 (by decide)]
    exact ready.inputSep
  · rw [registers 19 (by decide), activation.birth]
    exact ready.outputSep
  · rw [registers 19 (by decide), registers 56 (by decide)]
    exact ready.room

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLoop_progress {x : ExpanderLoopInput} {tapes : x.Tapes}
    {invariant : ℕ → ℕ → ExpanderLoopPhase x → Prop}
    (checks : ExpanderLoopObligations x tapes invariant) (clean : x.clean tapes)
    {tick firstWork : ℕ} {p : ExpanderLoopPhase x}
    (ready : ExpanderLoopReady x tapes tick firstWork p) (inv : invariant tick firstWork p) :
    (x.run tapes (tick + 1)).1 ∈ expanderTerminal x.budget x.n x.m x.eps x.phi x.rho x.eta ∨
    ∃ finish q, tick < finish ∧ (x.run tapes finish).1.G.length < (x.run tapes tick).1.G.length ∧
      ExpanderLoopReady x tapes finish firstWork q ∧ invariant finish firstWork q := by
  classical
  obtain terminal | ⟨id, deletion⟩ := expanderLoop_publish ready
  · exact Or.inl terminal
  obtain ⟨q, mounted, stores, activation⟩ := expanderLoop_activate ready clean deletion
  let atCallback := (x.run tapes q.callbackTick).1
  have callbackBorn : atCallback.machine.nr 61 = q.birth.length :=
    (activation.runFrame.control 61 (by decide)).trans
      ((activation.registers 61 (by decide)).trans (ready.capacity.trans (congrArg List.length activation.birth.symm)))
  have labels : atCallback.machine.nr 62 = x.n :=
    (activation.runFrame.control 62 (by decide)).trans
      ((activation.registers 62 (by decide)).trans ready.labels)
  have accepted : deliver x.n x.m 0 true (x.run tapes tick).1.G ([1, id], []) = some atCallback.G := by
    rw [activation.graph]
    exact deletion.accepted
  obtain ⟨dispatchTicks, dispatchCost, result⟩ := expanderLoop_dispatch x q atCallback
    (x.run tapes q.callbackTick).2 (x.run tapes tick).1.G id activation.pc activation.openState activation.live
    accepted ready.valid activation.flag (checks.liveCounter ready inv deletion activation) callbackBorn labels
  let dispatchAt := q.callbackTick + dispatchTicks
  have dispatched : x.step^[dispatchTicks] (x.run tapes q.callbackTick) = x.run tapes dispatchAt :=
    (x.run_add tapes q.callbackTick dispatchTicks).symm
  dsimp only at result
  rw [dispatched] at result
  obtain ⟨dispatchTape, decision⟩ := result
  have later : tick < q.callbackTick := lt_of_lt_of_le (Nat.lt_succ_self tick)
    (activation.earlier.trans activation.activation)
  have consume {i : ℕ} (hi : (x.run tapes i).1.G = (x.run tapes (tick + 1)).1.G) :
      (x.run tapes i).1.G.length < (x.run tapes tick).1.G.length := by
    rw [hi, ← deletion.size]
    exact Nat.lt_succ_self _
  by_cases retire : q.retires atCallback
  · obtain ⟨finish, next, time, graph, nextReady⟩ :=
      checks.replacement ready inv deletion activation decision dispatchTape dispatchCost retire
    exact Or.inr ⟨finish, next, later.trans_le ((Nat.le_add_right _ _).trans time), consume graph, nextReady⟩
  · obtain ⟨ticks, h⟩ := expanderLoop_replay x tapes tick firstWork id mounted dispatchTicks p q stores
      ready activation decision retire (expanderLoop_activatedSize ready clean deletion activation)
    let finish := dispatchAt + ticks
    dsimp only at h
    obtain ⟨pc, live, opened, graph, outputs, output, cells, view, regs, sameTape, drawsAfter, outside, range, work,
      replayBound⟩ := h
    have replay : ExpanderLoopReplayed x tapes tick dispatchAt finish q := by
      refine ⟨Nat.le_add_right _ _, pc, live, opened, graph, outputs, output, cells, view, regs,
        sameTape, drawsAfter, outside, ?_, ?_, ?_⟩
      · intro i start stop
        have eq : i = dispatchAt + (i - dispatchAt) := by omega
        rw [eq]
        exact range _ (by dsimp only [finish] at stop; omega)
      · change (x.run tapes finish).1.work = (x.run tapes dispatchAt).1.work + (finish - dispatchAt)
        simpa only [finish, Nat.add_sub_cancel_left] using work
      · rw [show finish - dispatchAt = ticks from Nat.add_sub_cancel_left _ _]
        exact ⟨stores.length, activation.storeCount.trans (Nat.sub_le _ _), replayBound⟩
    obtain ⟨observed, kept⟩ := checks.continued ready inv deletion activation decision retire replay
      dispatchCost (by simpa only [finish, dispatchAt, Nat.add_sub_cancel_left] using replayBound)
    exact Or.inr ⟨finish, q, later.trans_le
      ((Nat.le_add_right _ _).trans replay.afterReplay), consume graph,
      expanderLoop_continueReady ready deletion activation decision dispatchTape replay observed, kept⟩

theorem expanderLoop_terminal {x : ExpanderLoopInput} (tapes : x.Tapes)
    {invariant : ℕ → ℕ → ExpanderLoopPhase x → Prop}
    (checks : ExpanderLoopObligations x tapes invariant) (clean : x.clean tapes) :
    ∃ tick, (x.run tapes tick).1 ∈ expanderTerminal x.budget x.n x.m x.eps x.phi x.rho x.eta := by
  let ready (s : InteractionState × x.Tapes) :=
    ∃ i firstWork p, x.run tapes i = s ∧ ExpanderLoopReady x tapes i firstWork p ∧ invariant i firstWork p
  have advance (s : InteractionState × x.Tapes) (hs : ready s) :
      (∃ ticks, ((x.step^[ticks]) s).1 ∈ expanderTerminal x.budget x.n x.m x.eps x.phi x.rho x.eta) ∨
      ∃ ticks, ready ((x.step^[ticks]) s) ∧ ((x.step^[ticks]) s).1.G.length < s.1.G.length := by
    obtain ⟨tick, firstWork, p, rfl, start, inv⟩ := hs
    obtain terminal | ⟨next, q, later, smaller, nextReady, nextInv⟩ := expanderLoop_progress checks clean start inv
    · exact Or.inl ⟨1, by rw [← x.run_add tapes tick 1]; exact terminal⟩
    · refine Or.inr ⟨next - tick, ?_, ?_⟩
      · refine ⟨next, firstWork, q, ?_, nextReady, nextInv⟩
        rw [← x.run_add tapes tick (next - tick), Nat.add_sub_of_le later.le]
      · rwa [← x.run_add tapes tick (next - tick), Nat.add_sub_of_le later.le]
  obtain ⟨first, firstWork, p, start, inv⟩ := checks.initial
  obtain ⟨more, finish⟩ := expanderPassages_reach_terminal x.step ready
    (expanderTerminal x.budget x.n x.m x.eps x.phi x.rho x.eta) advance (x.run tapes first)
    ⟨first, firstWork, p, rfl, start, inv⟩
  exact ⟨first + more, by rw [x.run_add tapes first more]; exact finish⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- In the read-only observer, only the slot selected by the current
draw advances. This proves that its counters agree with the untouched
state of a future slot throughout a passage. -/
theorem expanderLoop_otherRead {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (start finish : ℕ) (slot : Fin (x.slots+1)) (time : start ≤ finish)
    (different : ∀ i, start ≤ i → i < finish → (x.run tapes i).1 ∈ schedulerDrawStates x.program →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ slot) :
    (p.trace tapes finish).2 slot = (p.trace tapes start).2 slot := by
  let read k := expanderBirthState x.program x.n x.m x.T x.eps x.graph x.strategy tapes k
  have project k : (read k).2 = (p.trace tapes k).2 :=
    (congrArg Prod.snd (expanderDeliveryTrace_projects x.addresses.publication x.program
      x.n x.m x.T x.eps x.graph x.strategy tapes k)).symm
  let step := routedReadStep (schedulerDrawStates x.program) (schedulerActiveSlot x.slots)
    (fun u r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) u) tapes
  have advance i : (step^[i]) (read start) = read (start + i) := by
    change (step^[i]) ((step^[start]) ({G := x.graph}, fun _ => 0)) =
      (step^[start + i]) ({G := x.graph}, fun _ => 0)
    rw [Nat.add_comm start i, Function.iterate_add_apply]
  have states i : (read i).1 = (x.run tapes i).1 :=
    expanderBirthState_eq_routed x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have avoiding (i : ℕ) (hi : i < finish-start) :
      ((step^[i]) (read start)).1 ∈ schedulerDrawStates x.program →
      schedulerActiveSlot x.slots ((step^[i]) (read start)).1 ≠ slot := by
    rw [advance, states]
    exact different (start+i) (by omega) (by omega)
  have same := expanderReadRun_preserves_other (schedulerDrawStates x.program) (schedulerActiveSlot x.slots)
    (fun u r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) u)
    tapes (read start) slot (finish-start) avoiding
  change ((step^[finish-start]) (read start)).2 slot = (read start).2 slot at same
  rwa [advance, Nat.add_sub_of_le time, project, project] at same

theorem expanderLoop_otherPublications {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (start finish : ℕ) (slot : Fin (x.slots+1)) (time : start ≤ finish)
    (different : ∀ i, start ≤ i → i < finish → (x.run tapes i).1.machine.pc = x.addresses.publication →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ slot) :
    (p.trace tapes finish).1.2 slot = (p.trace tapes start).1.2 slot := by
  classical
  let hit i := (x.run tapes (start+i)).1.machine.pc = x.addresses.publication ∧
    schedulerActiveSlot x.slots (x.run tapes (start+i)).1 = slot
  have count := expanderDeliveryTrace_count x.addresses.publication x.program x.n x.m x.T x.eps
    x.graph x.strategy tapes slot start (finish-start)
  change (p.trace tapes (start+(finish-start))).1.2 slot = (p.trace tapes start).1.2 slot +
    ((List.range (finish-start)).filter fun i => decide (hit i)).length at count
  have empty : (List.range (finish-start)).filter (fun i => decide (hit i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨small, test⟩ := List.mem_filter.mp hi
    have iBound := List.mem_range.mp small
    have atEntry : hit i := of_decide_eq_true test
    exact different (start+i) (by omega) (by omega) atEntry.1 atEntry.2
  simpa only [Nat.add_sub_of_le time, empty, List.length_nil, Nat.add_zero] using count

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderFreshBanks_of_childFrame {s t : ArithmeticState} (j : ℕ)
    (frame : ChildRunFrame s t) (hRange : j < 2 ^ s.nr 2) (hSlot : j ≠ s.nr 1) (hLog : j ≠ 0)
    (hNat : contextBankView s.nm (s.nr 56) (s.nr 2) j = fun _ => 0)
    (hReal : contextBankView s.rm (s.nr 56) (s.nr 2) j = fun _ => 0) :
    contextBankView t.nm (t.nr 56) (t.nr 2) j = (fun _ => 0) ∧
      contextBankView t.rm (t.nr 56) (t.nr 2) j = (fun _ => 0) := by
  have floor := frame.control 56 (by decide)
  have bits := frame.control 2 (by decide)
  rw [floor, bits]
  constructor <;> funext i
  · exact (frame.privateCell j hRange hSlot i (Or.inl hLog)).1.trans (congrFun hNat i)
  · exact (frame.privateCell j hRange hSlot i (Or.inl hLog)).2.trans (congrFun hReal i)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- A replay may update buffer cells, but those lie below the floor of
all private banks. Thus it preserves a different slot's bank. -/
theorem expanderLoop_bankOutside {s t : ArithmeticState} (cutoff slot : ℕ)
    (bounded : cutoff < s.nr 56)
    (sameFloor : t.nr 56 = s.nr 56) (sameBits : t.nr 2 = s.nr 2)
    (memory : ∀ i > cutoff, t.nm i = s.nm i ∧ t.rm i = s.rm i) :
    contextBankView t.nm (t.nr 56) (t.nr 2) slot = contextBankView s.nm (s.nr 56) (s.nr 2) slot ∧
      contextBankView t.rm (t.nr 56) (t.nr 2) slot = contextBankView s.rm (s.nr 56) (s.nr 2) slot := by
  rw [sameFloor, sameBits]
  constructor <;> funext i
  · unfold contextBankView
    apply (memory _ _).1
    unfold contextAddress
    have pos : 0 < 2^s.nr 2 := by positivity
    exact bounded.trans_le ((Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))
  · unfold contextBankView
    apply (memory _ _).2
    unfold contextAddress
    have pos : 0 < 2^s.nr 2 := by positivity
    exact bounded.trans_le ((Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))

/-- Localized suffix of the continuation trace. Only the mounted child
can read, and replay administration reads no random values. -/
theorem expanderLoop_continueUnused {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)} {slot : Fin (x.slots+1)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (old : ExpanderUnusedSlot p tapes tick slot) (other : q.slot.val < slot.val)
    (deleted : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1))
    (dispatchTape : (x.run tapes (q.callbackTick + dispatchTicks)).2 = (x.run tapes q.callbackTick).2)
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q)
    (startBankN : contextBankView (x.run tapes mounted).1.machine.nm ((x.run tapes mounted).1.machine.nr 56)
      ((x.run tapes mounted).1.machine.nr 2) slot.val = (fun _ => 0))
    (startBankR : contextBankView (x.run tapes mounted).1.machine.rm ((x.run tapes mounted).1.machine.nr 56)
      ((x.run tapes mounted).1.machine.nr 2) slot.val = (fun _ => 0))
    (otherBirth : ∀ i, tick ≤ i → i < finish → (x.run tapes i).1.machine.pc = x.addresses.sampledChild →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ slot) :
    ExpanderUnusedSlot q tapes finish slot := by
  let middle := (x.run tapes mounted).1
  let callback := (x.run tapes q.callbackTick).1
  let beforeReplay := (x.run tapes (q.callbackTick + dispatchTicks)).1
  let t := (x.run tapes finish).1
  have time : mounted ≤ finish := a.activation.trans ((Nat.le_add_right _ _).trans replay.afterReplay)
  have keepSlot : slot ≠ p.slot := by
    intro equal
    rw [a.slot, equal] at other
    omega
  have nr : middle.machine.nr 1 = p.slot.val := (a.registers 1 (by decide)).trans ready.slot
  have fit : slot.val < 2^middle.machine.nr 2 := by
    change slot.val < 2^((x.run tapes mounted).1.machine.nr 2)
    rw [a.registers 2 (by decide), ready.bits]
    exact (Nat.le_of_lt_succ slot.isLt).trans_lt (capacity_lt_two_pow_bits x.slots)
  have separate : slot.val ≠ middle.machine.nr 1 := by
    rw [nr, ← a.slot]
    exact (Nat.ne_of_lt other).symm
  have nonzero : slot.val ≠ 0 := by omega
  obtain ⟨natAtCallback, realAtCallback⟩ :=
    expanderFreshBanks_of_childFrame slot.val a.runFrame fit separate nonzero startBankN startBankR
  have floor : beforeReplay.machine.nr 56 = middle.machine.nr 56 :=
    (d.registers 56 (by decide) (by decide) (by decide)).trans (a.runFrame.control 56 (by decide))
  have enough : 3 * q.birth.length < beforeReplay.machine.nr 56 := by
    rw [floor, a.registers 56 (by decide), a.birth]
    have sep := ready.outputSep
    have room := ready.room
    omega
  obtain ⟨natAfterReplay, realAfterReplay⟩ := expanderLoop_bankOutside (3 * q.birth.length) slot.val enough
    (replay.fields 56 (by decide)) (replay.fields 2 (by decide)) replay.outside
  have nat : contextBankView t.machine.nm (t.machine.nr 56) (t.machine.nr 2) slot.val = fun _ => 0 := by
    rw [natAfterReplay, d.nat, d.registers 56 (by decide) (by decide) (by decide),
      d.registers 2 (by decide) (by decide) (by decide)]
    exact natAtCallback
  have real : contextBankView t.machine.rm (t.machine.nr 56) (t.machine.nr 2) slot.val = fun _ => 0 := by
    rw [realAfterReplay, d.real, d.registers 56 (by decide) (by decide) (by decide),
      d.registers 2 (by decide) (by decide) (by decide)]
    exact realAtCallback
  have lastReads : (q.trace tapes finish).2 = (q.trace tapes q.callbackTick).2 := by
    have order := (Nat.le_add_right q.callbackTick dispatchTicks).trans replay.afterReplay
    have h := q.read_preserved tapes q.callbackTick (finish - q.callbackTick) (by
      rw [Nat.add_sub_of_le order, replay.drawsAfter]
      have length := congrArg (fun s : InteractionState => s.history.2.2.length) d.state
      exact length)
    rwa [Nat.add_sub_of_le order] at h
  have firstReads : (q.trace tapes mounted).2 = (q.trace tapes tick).2 := by
    have order := Nat.le_of_succ_le a.earlier
    have h := q.read_preserved tapes tick (mounted - tick) (by
      rw [Nat.add_sub_of_le order, a.preDraws, deleted.draws])
    rwa [Nat.add_sub_of_le order] at h
  have childReads := expanderLoop_otherRead q tapes mounted q.callbackTick slot a.activation
    (fun i lo hi draw => by rw [a.owned i lo hi draw, a.slot]; exact Ne.symm keepSlot)
  have reads : (q.trace tapes finish).2 slot = 0 := by
    rw [lastReads, childReads, firstReads]
    exact old.noDraws
  have pubs := expanderLoop_otherPublications q tapes tick finish slot
    ((Nat.le_of_succ_le a.earlier).trans time) (by
      intro i lo hi atPub
      by_cases prior : i = tick
      · subst i
        unfold schedulerActiveSlot
        rw [ready.slot, dif_pos p.slot.isLt]
        exact Ne.symm keepSlot
      · exact (x.noPublicBefore tapes (tick+1) finish replay.outputs replay.opened replay.live
          i (by omega) hi atPub).elim)
  have tape : (x.run tapes finish).2 slot = tapes slot := by
    rw [replay.tapesAfter, dispatchTape, a.remaining, Function.update_of_ne keepSlot]
    exact old.tape
  exact ⟨fun i hi entry => by
    by_cases early : i < tick
    · exact old.noBirth i early entry
    · exact otherBirth i (Nat.le_of_not_gt early) hi entry,
    pubs.trans old.noPublications, reads, tape, nat, real⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Compile the child instructions, replay at most one store record per
instruction, and account for the coordinator's delivery and dispatch.
The dispatcher-table overhead depends only on the fixed program. -/
theorem expanderCheckpointWork (bits localWork stores dispatch : ℕ) (hStores : stores ≤ localWork) :
    (localWork * (4 * bits + 18) + 2) +
      (4 * bits + 16) +
      (1 + stores * (26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits)) +
      (8 * bits + 42) + dispatch ≤
    (100 + dispatch) * (bits + 2) ^ 2 * (localWork + 1) := by
  have loops :
      4 * bits + 18 + (26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits) ≤
        100 * (bits + 2) ^ 2 := by nlinarith
  have fixed : 2 + (4 * bits + 16) + 1 + (8 * bits + 42) ≤ 100 * (bits + 2) ^ 2 := by
    nlinarith
  let per := 26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits
  have hCopy := Nat.mul_le_mul_right per hStores
  have hDispatch : dispatch ≤ dispatch * (bits + 2) ^ 2 * (localWork + 1) := by
    have hPow : 1 ≤ (bits + 2) ^ 2 := Nat.succ_le_of_lt (by positivity)
    have hOne : 1 ≤ localWork + 1 := by omega
    calc
      _ = dispatch * 1 * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hPow) hOne
  calc
    _ ≤ localWork * (4 * bits + 18 + per) +
        (2 + (4 * bits + 16) + 1 + (8 * bits + 42)) + dispatch := by
      rw [Nat.mul_add localWork (4 * bits + 18) per]
      dsimp only [per] at hCopy ⊢
      omega
    _ ≤ localWork * (100 * (bits + 2) ^ 2) + 100 * (bits + 2) ^ 2 +
          dispatch * (bits + 2) ^ 2 * (localWork + 1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ loops) fixed) hDispatch
    _ = _ := by ring

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A restart happens only after losing at least half the starting edges.
The dense branch has at least as many starting edges as vertex labels. -/
theorem restartInitializationCharge {n before after : ℕ}
    (hDense : n ≤ before) (hHalf : 2 * after ≤ before) :
    n + after ≤ 3 * (before - after) := by omega

/-- The one unit of slack in each local update budget stays amortized:
each restart follows at least one deletion. -/
theorem phaseUpdateSlackBound (updates : List ℕ) (prefixUpdates : ℕ)
    (hUpdates : updates.sum ≤ prefixUpdates) (hPhases : updates.length ≤ prefixUpdates + 1) :
    (updates.map (· + 1)).sum ≤ 2 * prefixUpdates + 1 := by
  have hSum (items : List ℕ) : (items.map (· + 1)).sum = items.sum + items.length := by
    induction items with
    | nil => rfl
    | cons head tail ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  rw [hSum]
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderRestartInitialization_with_slack {n before live : ℕ}
    (hBefore : 0 < before) (hDense : n ≤ before) (hHalf : 2 * live ≤ before) :
    n + live + 1 ≤ 4 * (before - live) := by
  have charged := restartInitializationCharge hDense hHalf
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Replacement initialization includes one unit of work even for an
empty input. Each restart charges that term to its own deletion interval. -/
theorem expanderRestartInputs_prefix (n birth : ℕ) (restarts : List ℕ)
    (hPositive : (birth :: restarts).IsChain fun a _ => 0 < a)
    (hDense : (birth :: restarts).IsChain fun a _ => n ≤ a)
    (hHalf : (birth :: restarts).IsChain fun a b => 2 * b ≤ a) :
    let final := (birth :: restarts).getLast (by simp)
    final ≤ birth ∧ (restarts.map fun live => n + live + 1).sum ≤ 4 * (birth - final) := by
  induction restarts generalizing birth with
  | nil => simp
  | cons next rest ih =>
      obtain ⟨positive, positiveRest⟩ := List.isChain_cons_cons.mp hPositive
      obtain ⟨dense, denseRest⟩ := List.isChain_cons_cons.mp hDense
      obtain ⟨half, halfRest⟩ := List.isChain_cons_cons.mp hHalf
      have localBound := expanderRestartInitialization_with_slack positive dense half
      obtain ⟨finalBound, restBound⟩ := ih next positiveRest denseRest halfRest
      simp only [List.getLast_cons_cons, List.map_cons, List.sum_cons]
      constructor <;> omega

/-- An outer output's update charge combines the private update work,
all replacement initializations, and the coordinator's restart work. -/
theorem expanderPublishedPrefix_work (n birth updates : ℕ) (phases restarts : List ℕ)
    (hPositive : (birth :: restarts).IsChain fun a _ => 0 < a)
    (hDense : (birth :: restarts).IsChain fun a _ => n ≤ a)
    (hHalf : (birth :: restarts).IsChain fun a b => 2 * b ≤ a)
    (hDeleted : birth - (birth :: restarts).getLast (by simp) ≤ updates)
    (hPhaseUpdates : phases.sum ≤ updates) (hPhaseCount : phases.length ≤ updates + 1)
    (perUpdate perInit perRestart : ℝ)
    (hUpdate : 0 ≤ perUpdate) (hInit : 0 ≤ perInit) (hRestart : 0 ≤ perRestart)
    (updateWork initWork coordinatorWork : ℝ)
    (hUpdateWork : updateWork ≤ perUpdate * (((phases.map (· + 1)).sum : ℕ) : ℝ))
    (hInitWork : initWork ≤ perInit * ((restarts.map fun live => n + live + 1).sum : ℝ))
    (hCoordinatorWork : coordinatorWork ≤ perRestart * ((birth - (birth :: restarts).getLast (by simp) : ℕ) : ℝ)) :
    updateWork + initWork + coordinatorWork ≤
      (2 * perUpdate + 4 * perInit + perRestart) * ((updates : ℝ) + 1) := by
  let lost := birth - (birth :: restarts).getLast (by simp)
  have restartInputs := (expanderRestartInputs_prefix n birth restarts hPositive hDense hHalf).2
  have localUpdates := phaseUpdateSlackBound phases updates hPhaseUpdates hPhaseCount
  have hLost : (lost : ℝ) ≤ (updates : ℝ) := by exact_mod_cast hDeleted
  have hU : (((phases.map (· + 1)).sum : ℕ) : ℝ) ≤ 2 * (updates : ℝ) + 1 := by exact_mod_cast localUpdates
  have hI : ((restarts.map fun live => n + live + 1).sum : ℝ) ≤ 4 * (lost : ℝ) := by
    exact_mod_cast restartInputs
  have workU := hUpdateWork.trans (mul_le_mul_of_nonneg_left hU hUpdate)
  have workI := hInitWork.trans (mul_le_mul_of_nonneg_left
    (hI.trans (mul_le_mul_of_nonneg_left hLost (by norm_num))) hInit)
  have workR := hCoordinatorWork.trans (mul_le_mul_of_nonneg_left hLost hRestart)
  nlinarith only [workU, workI, workR, hUpdate, hInit, hRestart]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Charge the local continuation instructions together with the
previous virtual yield. This makes the private work increments telescope
even if an individual sampler update is expensive. -/
theorem expanderLoop_continuationCharge
    (bits localWork stores receive compute decide publish dispatch : ℕ)
    (stored : stores ≤ localWork)
    (who : receive ≤ 1 + ((8 * bits + 25) + 8) + dispatch)
    (run : compute ≤ localWork * (4 * bits + 18) + 2)
    (choose : decide ≤ 10)
    (replay : publish ≤ (4 * bits + 16) +
      (1 + stores * (26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits))) :
    receive + compute + decide + publish + 1 ≤
      (100 + (dispatch + 3)) * (bits + 2) ^ 2 * (localWork + 1) := by
  apply le_trans _ (expanderCheckpointWork bits localWork stores (dispatch + 3) stored)
  omega

theorem ExpanderLifetimeClock.start (scale virtual physical : ℕ) :
    ExpanderLifetimeClock scale virtual physical virtual physical := by
  exact ⟨le_rfl, le_rfl, by simp⟩

theorem ExpanderLifetimeClock.advance
    {scale virtualStart publicStart virtualNow publicNow virtualDelta publicDelta : ℕ}
    (clock : ExpanderLifetimeClock scale virtualStart publicStart virtualNow publicNow)
    (step : publicDelta ≤ scale * virtualDelta) :
    ExpanderLifetimeClock scale virtualStart publicStart (virtualNow + virtualDelta) (publicNow + publicDelta) := by
  refine ⟨clock.virtualOrder.trans (Nat.le_add_right _ _), clock.publicOrder.trans (Nat.le_add_right _ _), ?_⟩
  have publicOrder := clock.publicOrder
  have virtualOrder := clock.virtualOrder
  have pv : publicNow + publicDelta - publicStart = (publicNow - publicStart) + publicDelta := by omega
  have vv : virtualNow + virtualDelta - virtualStart = (virtualNow - virtualStart) + virtualDelta := by omega
  rw [pv, vv, Nat.mul_add]
  exact Nat.add_le_add clock.charge step

/-- At a publication the work since the first snapshot consists of the
continuation work of all phases, replacement initialization, and the
coordinator's work at restarts. Every quantity refers to this prefix. -/
structure ExpanderLoopCharges (n initial updates firstWork work : ℕ)
    (perUpdate perInit perRestart : ℝ) where
  phaseUpdates : List ℕ
  replacementSizes : List ℕ
  updateWork : ℝ
  initWork : ℝ
  restartWork : ℝ
  work_le : (work : ℝ) - firstWork ≤ updateWork + initWork + restartWork
  positiveBirths : (initial :: replacementSizes).IsChain fun a _ => 0 < a
  denseBirths : (initial :: replacementSizes).IsChain fun a _ => n ≤ a
  halvedBirths : (initial :: replacementSizes).IsChain fun a b => 2 * b ≤ a
  expiredDeletions : initial - (initial :: replacementSizes).getLast (by simp) ≤ updates
  countedDeletions : phaseUpdates.sum ≤ updates
  lifetimeCount : phaseUpdates.length ≤ updates + 1
  updateCharge : updateWork ≤ perUpdate * (((phaseUpdates.map (· + 1)).sum : ℕ) : ℝ)
  initCharge : initWork ≤ perInit * ((replacementSizes.map fun live => n + live + 1).sum : ℝ)
  restartCharge : restartWork ≤ perRestart *
    ((initial - (initial :: replacementSizes).getLast (by simp) : ℕ) : ℝ)

theorem ExpanderLoopCharges.bound {n initial updates firstWork work : ℕ}
    {perUpdate perInit perRestart : ℝ}
    (charge : ExpanderLoopCharges n initial updates firstWork work perUpdate perInit perRestart)
    (hUpdate : 0 ≤ perUpdate) (hInit : 0 ≤ perInit) (hRestart : 0 ≤ perRestart) :
    (work : ℝ) - firstWork ≤ (2 * perUpdate + 4 * perInit + perRestart) * ((updates : ℝ) + 1) := by
  exact charge.work_le.trans
    (expanderPublishedPrefix_work n initial updates charge.phaseUpdates charge.replacementSizes
      charge.positiveBirths charge.denseBirths charge.halvedBirths charge.expiredDeletions
      charge.countedDeletions charge.lifetimeCount perUpdate perInit perRestart hUpdate hInit hRestart
      charge.updateWork charge.initWork charge.restartWork charge.updateCharge charge.initCharge
      charge.restartCharge)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

theorem expanderLoop_freshHasOutput {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes) :
    ∃ k, p.seed.outputs.length < ((p.childStep tapes)^[k] p.seed).outputs.length := by
  cases mode : p.sampled
  · have h := expanderExactChildNext x.n p.birth.length p.birth.length x.eta
      ((10000 * x.childStrength : ℕ) : ℝ) p.birth (p.response tapes) (tapes p.slot)
      fresh.valid fresh.unit 0 rfl
    simpa only [interaction, Function.iterate_zero, id_eq, ExpanderLoopPhase.seed, ExpanderLoopPhase.childStep,
      ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using h
  · obtain ⟨success, _⟩ := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
      x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph p.birth
      x.strategy p.slot tapes (fresh.observed mode) fresh.valid fresh.unit (clean p.slot)
    have h := expanderConfiguredChildNext success 0 rfl
    have seed : supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
        (supplyRealParameter 2001 0 ({G := p.birth} : InteractionState)) = p.seed := by
      congr 1
      simp [supplyRealParameter]
    simpa only [Function.comp_apply, interaction, Function.iterate_zero, id_eq, seed, ExpanderLoopPhase.response,
      ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true] using h

theorem expanderLoop_firstCallback (x : ExpanderLoopInput) (p : ExpanderLoopPhase x)
    (s : InteractionState) (tapes : x.Tapes) (hPC : s.machine.pc = p.callback)
    (hDone : s.done = false) (hLive : s.machine.halted = false) (hFlag : s.machine.nr 63 = 0) :
    ∃ ticks ≤ 4, let t := (x.step^[ticks]) (s, tapes)
      t.2 = tapes ∧ t.1.machine.nr 60 = s.machine.nr 60 ∧ ExpanderLoopDecision x s t.1 ticks False := by
  cases mode : p.sampled
  · refine ⟨0, by decide, rfl, rfl, ⟨?_, False.elim, rfl, hLive, rfl, rfl, ?_, ?_, False.elim, ?_⟩⟩
    · intro _
      change s.machine.pc = x.addresses.replay
      simpa only [ExpanderLoopPhase.callback, mode, Bool.false_eq_true, if_false] using hPC
    · intros; rfl
    · intros; rfl
    · intro h _ _
      rw [hFlag] at h
      omega
  · let target := expanderCoordinatorClippedTarget x.D x.q x.strength
    let direct := s.machine.nr 54 ≤ target
    let ticks := if direct then 2 else 4
    let core : ArithmeticState :=
      {s.machine with pc := x.addresses.replay, nr := Function.update s.machine.nr 8 (if direct then target else 0)}
    let out := {s with machine := core, work := s.work + ticks}
    have atCallback : s.machine.pc = x.addresses.sampledCallback := by
      simpa only [ExpanderLoopPhase.callback, mode, if_true] using hPC
    have h := expanderCoordinator_callbackRouted x.D x.q x.strength x.n x.m x.T x.slots
      x.eps x.graph x.strategy s tapes atCallback hLive hDone
    have run : x.step^[ticks] (s, tapes) = (out, tapes) := by
      simpa only [ExpanderLoopInput.step, out, ticks, direct, target, core, hFlag, or_true, if_true] using h
    have nr j (ne : j ≠ 8) : out.machine.nr j = s.machine.nr j := Function.update_of_ne ne _ _
    refine ⟨ticks, by unfold ticks; split <;> decide, ?_⟩
    rw [run]
    refine ⟨rfl, nr 60 (by decide), ⟨fun _ => rfl, False.elim, rfl, hLive, rfl, rfl, fun j h _ _ => nr j h, ?_, False.elim, ?_⟩⟩
    · intro pc
      exact expanderActiveChildState_frame pc (nr 1 (by decide)) (nr 2 (by decide)) (nr 56 (by decide)) rfl
        (fun j hj => ⟨nr j (by omega), rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    · intro h _ _
      rw [hFlag] at h
      omega

/-- Start the new phase and replay its first private snapshot. The
output length follows from the corresponding exact or sampled guarantee. -/
theorem expanderLoop_freshPublish {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes)
    (hSize : ∀ j, let v := (p.childStep tapes)^[j] p.seed
      v.done = false → v.machine.halted = false → p.program[v.machine.pc]? = some .yield →
        v.outputs = [] → (readOutput v.machine).length ≤ p.birth.length) :
    ∃ childTicks callbackAt finish, start ≤ callbackAt ∧ callbackAt ≤ finish ∧
      let v := (p.childStep tapes)^[childTicks] p.seed
      let t := (x.run tapes finish).1
      t.machine.pc = x.addresses.publication ∧ t.machine.halted = false ∧ t.done = false ∧
      t.G = p.birth ∧ t.outputs = (x.run tapes start).1.outputs ∧
      readOutput t.machine = readOutput v.machine ∧ v.done = false ∧ v.machine.halted = false ∧
      p.program[v.machine.pc]? = some .yield ∧ v.outputs = [] ∧
      (x.run tapes callbackAt).1.machine.pc = p.callback ∧
      activeChildState t.machine (v.machine.pc + 1) =
        (pausedYield p.program x.n p.birth.length 0 p.birth.length x.eta p.birth true (tapes p.slot) v).machine ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∨ 56 ≤ j ∧ j ≤ 62 →
        t.machine.nr j = (x.run tapes start).1.machine.nr j) ∧
      t.machine.nr 54 = schedulerChildEntry p.entry p.program (v.machine.pc + 1) ∧
      ChildInputArrays t.machine x.n p.birth.length x.eta p.birth ([], []) ∧
      (∀ i ≤ 3 * p.birth.length, t.machine.nm i = v.machine.nm i ∧ t.machine.rm i = v.machine.rm i) ∧
      schedulerActiveSlot x.slots (x.run tapes callbackAt).1 = p.slot ∧
      (p.trace tapes finish).2 p.slot = v.history.2.2.length ∧
      (p.trace tapes finish).1.2 p.slot = 0 ∧
      (x.run tapes finish).2 p.slot = (fun i => tapes p.slot (v.history.2.2.length + i)) ∧
      (∀ i, 3 * p.birth.length < i → i < (x.run tapes start).1.machine.nr 56 →
        t.machine.nm i = (x.run tapes start).1.machine.nm i ∧
        t.machine.rm i = (x.run tapes start).1.machine.rm i) ∧
      (∀ slot : Fin (x.slots+1), p.slot.val < slot.val →
        contextBankView (x.run tapes start).1.machine.nm ((x.run tapes start).1.machine.nr 56)
          ((x.run tapes start).1.machine.nr 2) slot.val = (fun _ => 0) →
        contextBankView (x.run tapes start).1.machine.rm ((x.run tapes start).1.machine.nr 56)
          ((x.run tapes start).1.machine.nr 2) slot.val = (fun _ => 0) →
        contextBankView t.machine.nm (t.machine.nr 56) (t.machine.nr 2) slot.val = (fun _ => 0) ∧
        contextBankView t.machine.rm (t.machine.nr 56) (t.machine.nr 2) slot.val = (fun _ => 0)) ∧
      (∀ slot : Fin (x.slots+1), slot ≠ p.slot → (x.run tapes finish).2 slot = (x.run tapes start).2 slot) ∧
      (∀ i, start ≤ i → i < finish → (x.run tapes i).1 ∈ schedulerDrawStates x.program →
        schedulerActiveSlot x.slots (x.run tapes i).1 = p.slot) ∧
      t.work = (x.run tapes start).1.work + (finish - start) ∧
      v.work = childTicks ∧
      finish - start + 1 ≤ 103 * (x.bits + 2) ^ 2 * (childTicks + 1) := by
  let startState := x.run tapes start
  obtain ⟨pre, post, address, layout⟩ := p.layout
  have entry : startState.1.machine.pc = schedulerChildEntry pre.length p.program p.seed.machine.pc := by
    simpa only [ExpanderLoopPhase.seed, supplyRealParameter, schedulerChildEntry, List.take_zero, List.map_nil,
      List.sum_nil, Nat.add_zero, address] using fresh.pc
  obtain ⟨k, privateTicks, privateBound, stores, run⟩ :=
    expanderBoundedActivation x.slots pre post p.program p.callback x.n x.m x.T x.n p.birth.length p.birth.length
      x.eps x.eta x.graph p.birth x.strategy (p.response tapes) startState.1 p.seed startState.2 (tapes p.slot)
      entry fresh.view.symm fresh.arrays fresh.slotFit fresh.log fresh.opened
      (by rw [fresh.slot, fresh.unread]; simp [ExpanderLoopPhase.seed, supplyRealParameter]) (expanderLoop_freshHasOutput fresh clean)
  let callbackAt := start + privateTicks
  let callback := x.run tapes callbackAt
  let v := (p.childStep tapes)^[k] p.seed
  dsimp only at run
  rw [← layout] at run
  have arrived : (x.step^[privateTicks]) startState = callback := (x.run_add tapes start privateTicks).symm
  unfold ExpanderLoopInput.step at arrived
  rw [arrived] at run
  obtain ⟨atCallback, resumeRegister, privateWork, outputs, graph, view, frame, segment, trace, storesBound,
    vDone, vLive, vYield, empty, _, childWork, openCallback, liveCallback, tapeAfter, _, draws, owned⟩ := run
  have flag : callback.1.machine.nr 63 = 0 := (frame.control 63 (by decide)).trans fresh.flag
  obtain ⟨callbackTicks, dispatchBound, dispatchTape, dispatchCount, selection⟩ :=
    expanderLoop_firstCallback x p callback.1 callback.2 atCallback openCallback liveCallback flag
  let replayAt := callbackAt + callbackTicks
  let s := x.run tapes replayAt
  have moved : (x.step^[callbackTicks]) callback = s := (x.run_add tapes callbackAt callbackTicks).symm
  rw [moved] at selection
  rw [moved] at dispatchTape dispatchCount
  have ctl (j : ℕ) (h : j = 2 ∨ j = 56 ∨ j = 61) :
      s.1.machine.nr j = startState.1.machine.nr j :=
    (selection.registers j (by omega) (by omega) (by omega)).trans (frame.control j (by omega))
  have cap : s.1.machine.nr 61 = p.birth.length := (ctl 61 (by decide)).trans fresh.localCapacity
  have log : ChildLogSegment startState.1.machine s.1.machine stores := by
    obtain ⟨i, first, last, cells⟩ := segment
    refine ⟨i, first, (selection.registers 40 (by decide) (by decide) (by decide)).trans last, ?_⟩
    intro j
    rw [selection.nat]
    exact cells j
  have config : ChildLogConfigured s.1.machine := by
    have h := expanderLogConfigured_afterChild fresh.log frame segment
    refine ⟨?_, ?_, ?_⟩
    · rw [selection.registers 1 (by decide) (by decide) (by decide)]
      exact h.active
    · rw [selection.registers 41 (by decide) (by decide) (by decide),
        selection.registers 2 (by decide) (by decide) (by decide)]
      exact h.stride
    · rw [selection.registers 40 (by decide) (by decide) (by decide),
        selection.registers 2 (by decide) (by decide) (by decide),
        selection.registers 56 (by decide) (by decide) (by decide)]
      exact h.cursor
  have low (i : ℕ) (hi : i ≤ 3 * s.1.machine.nr 61) :
      s.1.machine.nm i = p.seed.machine.nm i ∧ s.1.machine.rm i = p.seed.machine.rm i := by
    rw [cap] at hi
    exact ⟨(congrFun selection.nat i).trans ((frame.natCell i (hi.trans_lt fresh.room)).trans
      (fresh.zeros i hi).1), (congrFun selection.real i).trans
      ((frame.realCell i (hi.trans_lt fresh.room)).trans (fresh.zeros i hi).2)⟩
  obtain ⟨replayTicks, replayBound, replayTape, atPub, pubLive, state, output, copied,
    saved, outside, replayRegs, _⟩ :=
    expanderCoordinator_replayContinued x.D x.q x.strength x.n x.m x.T x.slots p.birth.length
      x.eps x.eta x.graph p.birth x.strategy p.program (tapes p.slot) s.2 s.1 v startState.1.machine
      p.seed.machine stores (selection.replay (fun h => h))
      ((congrArg InteractionState.done selection.state).trans openCallback) selection.live vDone vLive vYield
      ((selection.view _).trans view) config (ctl 2 (by decide)) (ctl 56 (by decide))
      log fresh.zeroLog trace low (by rw [cap]; exact hSize k vDone vLive vYield empty)
      (by rw [cap, ctl 2 (by decide), fresh.bits]; exact expanderReplayCapacity x.m p.birth.length fresh.capacity)
      (by rw [cap, ctl 56 (by decide)]; exact fresh.room)
  let finish := replayAt + replayTicks
  refine ⟨k, callbackAt, finish, by dsimp [callbackAt]; omega, by dsimp [finish, replayAt]; omega, ?_⟩
  have reached : (x.step^[replayTicks]) s = x.run tapes finish := (x.run_add tapes replayAt replayTicks).symm
  unfold ExpanderLoopInput.step at reached
  rw [reached] at replayTape atPub pubLive state output copied saved outside replayRegs
  have regs (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∨ 56 ≤ j ∧ j ≤ 62) :
      (x.run tapes finish).1.machine.nr j = startState.1.machine.nr j :=
    (replayRegs j (by omega)).trans
      ((show s.1.machine.nr j = callback.1.machine.nr j from by
        by_cases same : j = 60
        · subst j; exact dispatchCount
        · exact selection.registers j (by omega) (by omega) same).trans (frame.control j (by omega)))
  have opened := (congrArg InteractionState.done state).trans
    ((congrArg InteractionState.done selection.state).trans openCallback)
  have outerOutputs := (congrArg InteractionState.outputs state).trans
    ((congrArg InteractionState.outputs selection.state).trans outputs)
  have slotAtCallback : schedulerActiveSlot x.slots callback.1 = p.slot := by
    unfold schedulerActiveSlot
    rw [frame.control 1 (by decide), fresh.slotReg, dif_pos p.slot.isLt]
  have noMoreDraws : (x.run tapes finish).1.history.2.2 = callback.1.history.2.2 :=
    by
      have a := congrArg (fun z : InteractionState => z.history.2.2) state
      have b := congrArg (fun z : InteractionState => z.history.2.2) selection.state
      exact a.trans b
  have nextDraw := p.read_owned tapes start callbackAt (by dsimp [callbackAt]; omega) (by
    intro i lo hi isDraw
    have eq : i = start + (i - start) := by omega
    rw [eq, x.run_add tapes] at isDraw ⊢
    exact (owned (i - start) (by dsimp [callbackAt] at hi; omega) isDraw).trans fresh.slot)
  have drawEq : (p.trace tapes finish).2 = (p.trace tapes callbackAt).2 := by
    have hLe : callbackAt ≤ finish := by dsimp [finish, replayAt]; omega
    have h := p.read_preserved tapes callbackAt (finish - callbackAt) (by
      rw [Nat.add_sub_of_le hLe, noMoreDraws])
    rwa [Nat.add_sub_of_le hLe] at h
  have noPublic : (p.trace tapes finish).1.2 p.slot = 0 := by
    have hLe : start ≤ finish := by dsimp [finish, replayAt, callbackAt]; omega
    have h := p.callback_count_preserved tapes start (finish - start) (by
      intro i hi
      exact x.noPublicBefore tapes start finish outerOutputs opened pubLive _ (by omega) (by omega))
    rwa [Nat.add_sub_of_le hLe, fresh.emptyPublications] at h
  have hk : privateTicks ≤ k * (4 * x.bits + 18) + 2 := by rwa [fresh.bits] at privateBound
  have hr := replayBound
  rw [ctl 2 (by decide), fresh.bits] at hr
  have workV : v.work = k := by
    change v.work = p.seed.work + k at childWork
    simpa [ExpanderLoopPhase.seed, supplyRealParameter] using childWork
  refine ⟨atPub, pubLive, (congrArg InteractionState.done state).trans
    ((congrArg InteractionState.done selection.state).trans openCallback), ?_, outerOutputs, output,
    vDone, vLive, vYield, empty, atCallback, saved, regs, ?_, ?_, ?_, slotAtCallback, ?_,
    noPublic, ?_, ?_, ?_, ?_, ?_, ?_, workV, ?_⟩
  · have a := congrArg InteractionState.G state
    have b := congrArg InteractionState.G selection.state
    exact a.trans (b.trans (graph.trans fresh.graph))
  · rw [address] at resumeRegister
    exact (replayRegs 54 (by decide)).trans
      ((selection.registers 54 (by decide) (by decide) (by decide)).trans
        resumeRegister)
  · let before := startState.1.machine
    let after := (x.run tapes finish).1.machine
    have preserve {α : Type} {old new : ℕ → α} {j : ℕ} {values : List α}
        (lo : 17 ≤ j) (hi : j ≤ 20) (arr : ChildArray old (before.nr j) (before.nr (j+4)) values)
        (memory : ∀ i, 3 * p.birth.length < i → i < before.nr 56 → new i = old i) :
        ChildArray new (after.nr j) (after.nr (j+4)) values := by
      rw [show after.nr j = before.nr j from regs j (by omega),
        show after.nr (j+4) = before.nr (j+4) from regs (j+4) (by omega)]
      refine ⟨arr.length_eq, fun i h => ?_⟩
      have space := fresh.arrays.reserved j lo hi
      have place := fresh.inputOutside j lo hi
      change before.nr j + before.nr (j+4) ≤ before.nr 56 at space
      change 3*p.birth.length < before.nr j at place
      have len := arr.length_eq
      exact (memory _ (by omega) (by omega)).trans (arr.cells i h)
    have nat i lo hi := (outside i (by rwa [cap])).1.trans
      ((congrFun selection.nat i).trans (frame.natCell i hi))
    have real i lo hi := (outside i (by rwa [cap])).2.trans
      ((congrFun selection.real i).trans (frame.realCell i hi))
    refine ⟨preserve (by decide) (by decide) fresh.arrays.initN nat,
      preserve (by decide) (by decide) fresh.arrays.initR real,
      preserve (by decide) (by decide) fresh.arrays.updateN nat,
      preserve (by decide) (by decide) fresh.arrays.updateR real, ?_⟩
    intro j lo hi
    rw [regs j (by omega), regs (j+4) (by omega), regs 56 (by omega)]
    exact fresh.arrays.reserved j lo hi
  · intro i hi
    exact copied i (by rwa [cap])
  · rw [drawEq]
    change (p.trace tapes callbackAt).2 p.slot = v.history.2.2.length
    change (p.trace tapes callbackAt).2 p.slot + startState.1.history.2.2.length =
      (p.trace tapes start).2 p.slot + callback.1.history.2.2.length at nextDraw
    rw [fresh.emptyReads, Nat.zero_add] at nextDraw
    change callback.1.history.2.2.length + 0 = startState.1.history.2.2.length + v.history.2.2.length at draws
    omega
  · rw [replayTape, dispatchTape, tapeAfter, fresh.slot, Function.update_self]
    rfl
  · intro i lo hi
    have region := outside i (by rwa [cap])
    exact ⟨region.1.trans ((congrFun selection.nat i).trans (frame.natCell i hi)),
      region.2.trans ((congrFun selection.real i).trans (frame.realCell i hi))⟩
  · intro slot high firstNat firstReal
    have fits : slot.val < 2^startState.1.machine.nr 2 := by
      rw [fresh.bits]
      exact (Nat.le_of_lt_succ slot.isLt).trans_lt (capacity_lt_two_pow_bits x.slots)
    have different : slot.val ≠ startState.1.machine.nr 1 := by rw [fresh.slotReg]; omega
    obtain ⟨n, r⟩ := expanderFreshBanks_of_childFrame slot.val frame
      fits different (by omega) firstNat firstReal
    have base : startState.1.machine.nr 56 = callback.1.machine.nr 56 := (frame.control 56 (by decide)).symm
    have bits : startState.1.machine.nr 2 = callback.1.machine.nr 2 := (frame.control 2 (by decide)).symm
    rw [regs 56 (by decide), regs 2 (by decide)]
    constructor <;> funext i
    · unfold contextBankView
      have highCell : 3*p.birth.length <
          contextAddress (startState.1.machine.nr 2) slot.val (startState.1.machine.nr 56+i) := by
        unfold contextAddress
        have pos : 0 < 2^startState.1.machine.nr 2 := by positivity
        exact fresh.room.trans_le ((Nat.le_add_right _ _).trans
          ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))
      rw [(outside _ (by rwa [cap])).1, selection.nat]
      exact congrFun (by rwa [base, bits] : contextBankView callback.1.machine.nm (startState.1.machine.nr 56)
        (startState.1.machine.nr 2) slot.val = fun _ => 0) i
    · unfold contextBankView
      have highCell : 3*p.birth.length <
          contextAddress (startState.1.machine.nr 2) slot.val (startState.1.machine.nr 56+i) := by
        unfold contextAddress
        have pos : 0 < 2^startState.1.machine.nr 2 := by positivity
        exact fresh.room.trans_le ((Nat.le_add_right _ _).trans
          ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))
      rw [(outside _ (by rwa [cap])).2, selection.real]
      exact congrFun (by rwa [base, bits] : contextBankView callback.1.machine.rm (startState.1.machine.nr 56)
        (startState.1.machine.nr 2) slot.val = fun _ => 0) i
  · intro slot ne
    rw [replayTape, dispatchTape, tapeAfter, fresh.slot, Function.update_of_ne ne]
  · intro i lo hi draw
    by_cases interior : i < callbackAt
    · have eq : i = start + (i-start) := by omega
      rw [eq, x.run_add tapes] at draw ⊢
      exact (owned _ (by dsimp [callbackAt] at interior; omega) draw).trans fresh.slot
    · have le : callbackAt ≤ i := Nat.le_of_not_gt interior
      exact (expanderLoop_noDrawAt (congrArg List.length noMoreDraws) i le hi draw).elim
  · have a := congrArg InteractionState.work state
    have b := congrArg InteractionState.work selection.state
    change (x.run tapes finish).1.work = s.1.work + replayTicks at a
    change s.1.work = callback.1.work + callbackTicks at b
    change callback.1.work = startState.1.work + privateTicks at privateWork
    rw [a, b, privateWork]
    change startState.1.work + privateTicks + callbackTicks + replayTicks =
      startState.1.work + (start + privateTicks + callbackTicks + replayTicks - start)
    omega
  · dsimp only [finish, replayAt, callbackAt]
    have charge := expanderLoop_continuationCharge x.bits k stores.length 0 privateTicks callbackTicks
      replayTicks 0 storesBound (by omega) hk (by omega) hr
    norm_num at charge
    omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxHeartbeats 600000

set_option maxRecDepth 4096

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLoop_freshOutputCapacity {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes)
    (j : ℕ) :
    let v := (p.childStep tapes)^[j] p.seed
    v.done = false → v.machine.halted = false → p.program[v.machine.pc]? = some .yield →
      v.outputs = [] → (readOutput v.machine).length ≤ p.birth.length := by
  let v := (p.childStep tapes)^[j] p.seed
  change v.done = false → v.machine.halted = false → p.program[v.machine.pc]? = some .yield →
    v.outputs = [] → (readOutput v.machine).length ≤ p.birth.length
  intro opened live fetched empty
  have graph : v.G = p.birth :=
    expanderGraph_of_sameOutputCount p.program x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.seed j (by change v.outputs.length = p.seed.outputs.length; rw [empty]; rfl)
  cases mode : p.sampled
  · let raw := interaction exactStorageOnlineProgram x.n p.birth.length 0 p.birth.length
      x.eta p.birth true (p.response tapes) (tapes p.slot) j
    have state := p.exactRun tapes mode j
    have rawDone : raw.done = false := (congrArg InteractionState.done state).symm.trans opened
    have rawLive : raw.machine.halted = false :=
      (congrArg (fun s : InteractionState => s.machine.halted) state).symm.trans live
    have rawYield : exactStorageOnlineProgram[raw.machine.pc]? = some .yield :=
      (congrArg (fun s : InteractionState => exactStorageOnlineProgram[s.machine.pc]?) state).symm.trans
        (by simpa only [ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using fetched)
    have exactOut := (expanderExactCheckpoint x.n p.birth.length p.birth.length x.eta p.birth
      (p.response tapes) (tapes p.slot) fresh.valid fresh.unit j rawDone rawLive rawYield).2.1
    have equal : (readOutput v.machine).length = v.G.length := by
      change (readOutput ((p.childStep tapes)^[j] p.seed).machine).length = ((p.childStep tapes)^[j] p.seed).G.length
      rw [state]
      exact exactOut.length_eq
    rw [equal, graph]
  · obtain ⟨success, _⟩ := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
      x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph p.birth
      x.strategy p.slot tapes (fresh.observed mode) fresh.valid fresh.unit (clean p.slot)
    have bound := expanderConfiguredCheckpoint_bounds success j
    have seed : supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
        (supplyRealParameter 2001 0 ({G := p.birth} : InteractionState)) = p.seed := by
      congr 1
      simp [supplyRealParameter]
    have evidence := bound (by simpa only [v, seed, ExpanderLoopPhase.response, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program,
      mode, if_true] using opened)
      (by simpa only [v, seed, ExpanderLoopPhase.response, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true] using live)
      (by simpa only [v, seed, ExpanderLoopPhase.response, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true] using fetched)
    obtain ⟨_, _, supported, _, _, _⟩ := evidence
    have size : (readOutput v.machine).length ≤ v.G.length := by
      simpa only [v, seed, ExpanderLoopPhase.response, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true] using
        expanderReweighted_length_le supported
    rwa [graph] at size

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The common transition from a new child's entry to its first public
snapshot. The caller supplies the prefix inherited from the previous
birth and the resource certificate for this publication. -/
theorem expanderLoop_freshReady {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes)
    (prior : p.prior = ([], [])) (inputs : ExpanderInputs x.n x.phi x.rho p.birth)
    (balance : p.birth.length + (x.run tapes start).1.outputs.length = x.graph.length)
    (snapshot : ∀ k finish,
      let q : ExpanderLoopPhase x := {p with childTick := k}
      (x.run tapes finish).1.G = p.birth →
      (x.run tapes finish).1.outputs = (x.run tapes start).1.outputs →
      readOutput (x.run tapes finish).1.machine = readOutput (q.child tapes).machine →
      (q.child tapes).done = false → (q.child tapes).machine.halted = false →
      q.program[(q.child tapes).machine.pc]? = some .yield → (q.child tapes).outputs = [] →
      (x.run tapes finish).1.work = (x.run tapes start).1.work + (finish - start) →
      (q.child tapes).work = k →
      finish - start + 1 ≤ 103 * (x.bits + 2) ^ 2 * (k + 1) →
      ∃ firstWork : ℕ,
        (firstWork : ℝ) ≤ initBudget x.budget x.n x.m x.eps ∧
        ((x.run tapes finish).1.outputs.head?.map Snapshot.work = some firstWork ∨
         (x.run tapes finish).1.outputs = [] ∧ firstWork = (x.run tapes finish).1.work + 1) ∧
        (∀ j o, (x.run tapes finish).1.outputs[j]? = some o →
          expanderPublishedFrame x.budget x.n x.m j firstWork x.eps x.phi x.rho x.eta o) ∧
        expanderPublishedFrame x.budget x.n x.m (x.run tapes finish).1.outputs.length firstWork
          x.eps x.phi x.rho x.eta
          ⟨(x.run tapes finish).1.G, readOutput (x.run tapes finish).1.machine, (x.run tapes finish).1.work + 1⟩) :
    ∃ finish firstWork next, start ≤ finish ∧ (x.run tapes finish).1.G = p.birth ∧
      ExpanderLoopReady x tapes finish firstWork next ∧ ExpanderFreshPassageData tapes start finish p next := by
  obtain ⟨k, callback, finish, reached, afterCallback, pub, live, openState, graph, outputs, output,
    done, childLive, childYield, firstChild, callbackPC, virtual, regs, saved, arrays, cells,
    callbackSlot, drawCount, callbackCount, tape, memory, banks, otherTape, reads, work, virtualWork, passageCost⟩ :=
    expanderLoop_freshPublish fresh clean (expanderLoop_freshOutputCapacity fresh clean)
  let q : ExpanderLoopPhase x := {p with childTick := k, callbackTick := callback}
  obtain ⟨firstWork, init, first, previous, current⟩ :=
    snapshot k finish graph outputs output done childLive childYield firstChild work virtualWork passageCost
  have emptyChild : (q.child tapes).outputs = [] := firstChild
  have emptySize : (q.child tapes).outputs.length = p.seed.outputs.length := by
    rw [emptyChild]
    rfl
  have fetch : q.program[(q.child tapes).machine.pc]? = some .yield := childYield
  have childGraph : (q.child tapes).G = p.birth :=
    expanderGraph_of_sameOutputCount p.program x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.seed k emptySize
  have transcript : RecordedUpdatePrefix (q.child tapes).outputs.length (q.child tapes).history.1 := by
    exact expanderChildTranscript_between p.program x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.seed k
      emptySize (by change RecordedUpdatePrefix 0 []; constructor)
  have pubSlot : schedulerActiveSlot x.slots (x.run tapes finish).1 = p.slot := by
    unfold schedulerActiveSlot
    rw [regs 1 (by decide), fresh.slotReg, dif_pos p.slot.isLt]
  have ordinal := p.callback_count_one tapes finish pub pubSlot
  have childOrdinal := expanderPausedOrdinal q.program x.n q.birth.length q.birth.length x.eta
    q.birth (tapes q.slot) (q.child tapes) done childLive childYield transcript
  refine ⟨finish, firstWork, q, reached.trans afterCallback, graph, ?_,
    ⟨rfl, rfl, rfl, rfl, reached.trans afterCallback, graph, firstChild, virtualWork, outputs, work,
      passageCost, regs, memory, banks, otherTape, reads⟩⟩
  refine
    { pc := pub
      live := live
      openState := openState
      valid := graph.symm ▸ fresh.valid
      updates := by rwa [graph, outputs]
      first := first
      init := init
      previous := previous
      current := current
      birthValid := fresh.valid
      birthUnit := fresh.unit
      birthInputs := inputs
      birthCapacity := fresh.capacity
      birthObserved := fresh.observed
      childOpen := done
      childLive := childLive
      childYield := childYield
      childGraph := childGraph.trans graph.symm
      childDeletions := by simp only [emptyChild, childGraph, List.length_nil, Nat.zero_add]; rfl
      transcript := transcript
      readPrefix := q.childVisible tapes done childLive childYield
      callbackBefore := afterCallback
      callbackAddress := callbackPC
      callbackSlot := callbackSlot
      callbackCount := ?_
      readCount := drawCount
      unread := tape
      slot := (regs 1 (by decide)).trans fresh.slotReg
      activeSlot := fresh.slotPositive
      bits := (regs 2 (by decide)).trans fresh.bits
      labels := (regs 62 (by decide)).trans fresh.labels
      capacity := (regs 61 (by decide)).trans fresh.localCapacity
      input := prior.symm ▸ arrays
      inputOutside := fun j lo hi => by rw [regs j (by omega)]; exact fresh.inputOutside j lo hi
      inputSep := by rw [regs 17 (by decide), regs 21 (by decide), regs 19 (by decide)]; exact fresh.inputSep
      outputSep := by rw [regs 19 (by decide)]; exact fresh.inputOutside 19 (by decide) (by decide)
      room := by rw [regs 19 (by decide), regs 56 (by decide)]; exact fresh.outputRoom
      saved := saved
      savedMember := ?_
      virtual := virtual
      outputCells := cells }
  · change (p.trace tapes (finish + 1)).1.2 p.slot = childYieldCount (q.paused tapes).history
    rw [ordinal, callbackCount]
    rw [emptyChild, List.length_nil, Nat.zero_add] at childOrdinal
    exact childOrdinal.symm
  · rw [saved]
    change schedulerChildEntry p.entry p.program ((q.child tapes).machine.pc + 1) ∈ _
    cases mode : p.sampled
    · simpa only [ExpanderLoopPhase.entry, ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using
        expanderExact_savedTarget x.D x.q x.strength (q.child tapes).machine.pc
          (by simpa only [q, ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using fetch)
    · simpa only [ExpanderLoopPhase.entry, ExpanderLoopPhase.program, mode, if_true] using
        expanderSampled_savedTarget x.D x.q x.strength (q.child tapes).machine.pc
          (by simpa only [q, ExpanderLoopPhase.program, mode, if_true] using fetch)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- Only public checkpoints need an accuracy certificate. A retained
sampled checkpoint uses the additive bound at the current birth scale. -/
theorem expanderLoop_snapshot {x : ExpanderLoopInput} {birth : Graph} {o : Snapshot}
    (valid : ValidGraph x.n o.G) (inputs : ExpanderInputs x.n x.phi x.rho o.G)
    (born : ValidGraph x.n birth) (birthInputs : ExpanderInputs x.n x.phi x.rho birth)
    (sublist : o.G.Sublist birth)
    (quality : o.H.Perm o.G ∨
      (birth.length ≤ 2 * o.G.length ∧ 0 ≤ initialMaxDegree x.n birth ∧
        opNorm (laplacian x.n o.H - laplacian x.n o.G) ≤ x.eta * initialMaxDegree x.n birth)) :
    ExpanderPhaseFrame x.n x.phi x.rho x.eta o := by
  refine ⟨valid, ?_⟩
  rcases quality with exactOut | ⟨retained, degree, additive⟩
  · exact Or.inl exactOut
  · exact Or.inr ⟨birth, born, birthInputs, inputs, sublist, retained, degree, additive⟩

theorem expanderLoop_continueObservations {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)} (ready : ExpanderLoopReady x tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (activation : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (decision : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1))
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q)
    (sublist : (q.child tapes).G.Sublist q.birth)
    (quality : (readOutput (q.child tapes).machine).Perm (q.child tapes).G ∨
      (q.birth.length ≤ 2 * (q.child tapes).G.length ∧ 0 ≤ initialMaxDegree x.n q.birth ∧
        opNorm (laplacian x.n (readOutput (q.child tapes).machine) - laplacian x.n (q.child tapes).G) ≤
          x.eta * initialMaxDegree x.n q.birth))
    (support : ReweightedSubgraph x.n (q.child tapes).G (readOutput (q.child tapes).machine))
    (size : ((readOutput (q.child tapes).machine).length : ℝ) ≤ sizeBudget x.budget x.n x.m x.eps)
    (work : (((x.run tapes finish).1.work + 1 : ℕ) : ℝ) - firstWork ≤
      updateBudget x.budget x.m (x.run tapes finish).1.outputs.length x.eps) :
    ExpanderContinuedObservations x tapes finish firstWork q := by
  refine ⟨?_, expanderLoop_continueArrays ready activation decision replay,
    expanderLoop_continueDraws ready deletion activation decision replay⟩
  have live := activation.childGraph.trans replay.graph.symm
  have frame := expanderLoop_snapshot (x := x)
    (o := ⟨(q.child tapes).G, readOutput (q.child tapes).machine, 0⟩)
    (activation.childGraph.symm ▸ deletion.valid) (activation.childGraph.symm ▸ deletion.inputs)
    (activation.birth.symm ▸ ready.birthValid) (activation.birth.symm ▸ ready.birthInputs)
    sublist quality
  refine ⟨replay.graph.symm ▸ deletion.inputs, ?_, ?_, ?_, work⟩
  · simpa only [ExpanderPhaseFrame, ← live, replay.output] using frame
  · simpa only [← live, replay.output] using support
  · rwa [replay.output]

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

open Lean Elab Command

lemma le_foldl_max_loop (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

lemma initialMaxDegree_nonneg (n : ℕ) (G : Graph) :
    0 ≤ initialMaxDegree n G := by
  unfold initialMaxDegree
  exact le_foldl_max_loop _ 0

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem exact_output_reweighted {n : ℕ} {G H : Graph}
    (hG : ValidGraph n G) (h : H.Perm G) : ReweightedSubgraph n G H := by
  refine ⟨(h.map Edge.id).nodup_iff.mpr hG.1, ?_⟩
  intro e he
  have hm := h.mem_iff.mp he
  obtain ⟨hu,hv,hne,hw⟩ := hG.2 e hm
  exact ⟨hu,hv,hne,hw.le,e,hm,rfl,Or.inl ⟨rfl,rfl⟩⟩

end AdaptiveRefresh.Main

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- The established child proofs supply all facts about the private
snapshot. The outer loop pays for linking the child into physical RAM. -/
structure ExpanderLoopPrivateFacts {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) : Prop where
  support : ReweightedSubgraph x.n (p.child tapes).G (readOutput (p.child tapes).machine)
  size : ((readOutput (p.child tapes).machine).length : ℝ) ≤
    if p.sampled then sizeBudget x.childBudget x.n p.birth.length x.eta else (p.child tapes).G.length
  quality : (readOutput (p.child tapes).machine).Perm (p.child tapes).G ∨
    opNorm (laplacian x.n (readOutput (p.child tapes).machine) - laplacian x.n (p.child tapes).G) ≤
      x.eta * initialMaxDegree x.n p.birth
  privateWork : ∃ first : ℕ,
    (first : ℝ) ≤ max ((11 + 22 * p.birth.length : ℕ) : ℝ)
      (initBudget x.childBudget x.n p.birth.length x.eta) ∧
    (((p.child tapes).work + 1 : ℕ) : ℝ) - first ≤
      max ((27 * (p.child tapes).outputs.length : ℕ) : ℝ)
        (updateBudget x.childBudget p.birth.length (p.child tapes).outputs.length x.eta)

theorem expanderLoop_privateFacts {x : ExpanderLoopInput} {p : ExpanderLoopPhase x}
    {tapes : x.Tapes} (clean : x.clean tapes)
    (observed : p.sampled = true →
      expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy p.slot tapes =
        (true, initialNatInput x.n p.birth.length p.birth))
    (valid : ValidGraph x.n p.birth) (unit : UnweightedInput p.birth)
    (liveValid : ValidGraph x.n (p.child tapes).G)
    (openState : (p.child tapes).done = false) (live : (p.child tapes).machine.halted = false)
    (yielded : p.program[(p.child tapes).machine.pc]? = some .yield) :
    ExpanderLoopPrivateFacts p tapes := by
  cases mode : p.sampled
  · let raw := interaction exactStorageOnlineProgram x.n p.birth.length 0 p.birth.length x.eta p.birth
      true (p.response tapes) (tapes p.slot) p.childTick
    have run : p.child tapes = supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ) raw :=
      p.exactRun tapes mode p.childTick
    have openRaw : raw.done = false := (congrArg InteractionState.done run).symm.trans openState
    have liveRaw : raw.machine.halted = false := (congrArg (fun s : InteractionState => s.machine.halted) run).symm.trans live
    have yieldRaw : exactStorageOnlineProgram[raw.machine.pc]? = some .yield := by
      rw [run] at yielded
      simpa only [ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false, supplyRealParameter] using yielded
    obtain ⟨_, exactOut, cost⟩ := expanderExactCheckpoint x.n p.birth.length p.birth.length x.eta p.birth
      (p.response tapes) (tapes p.slot) valid unit p.childTick openRaw liveRaw yieldRaw
    have perm : (readOutput (p.child tapes).machine).Perm (p.child tapes).G := by
      rw [run]
      exact exactOut
    have hw : (p.child tapes).work + 1 = 11 + 22 * p.birth.length + 27 * (p.child tapes).outputs.length := by
      rw [run]
      exact cost
    refine ⟨exact_output_reweighted liveValid perm, ?_, Or.inl perm,
      ⟨11 + 22 * p.birth.length, le_max_left _ _, ?_⟩⟩
    · simp only [mode, Bool.false_eq_true, if_false, perm.length_eq, le_rfl]
    · apply le_trans _ (le_max_left _ _)
      rw [hw, Nat.cast_add]
      linarith
  · have cert := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
      x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph p.birth
      x.strategy p.slot tapes (observed mode) valid unit (clean p.slot)
    have success : Successful (sampledRefreshProgram x.childStrength) x.childBudget x.n p.birth.length 0
        p.birth.length x.eta p.birth true (p.response tapes)
        (fun live output => opNorm (laplacian x.n output - laplacian x.n live) ≤
          x.eta * initialMaxDegree x.n p.birth) (tapes p.slot) := by
      simpa only [ExpanderLoopInput.childBudget, ExpanderLoopPhase.response] using cert.1
    have seed : supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
        (supplyRealParameter 2001 0 ({G := p.birth} : InteractionState)) = p.seed := by
      congr 1
      simp [supplyRealParameter]
    have step : onlineStep (configurableAdditiveProgram 2000 2001) x.n p.birth.length 0 p.birth.length
        x.eta p.birth true (p.response tapes) (tapes p.slot) = p.childStep tapes := by
      simp only [ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true]
    obtain ⟨first, init, support, quality, size, charge⟩ :=
      expanderConfiguredCheckpoint_bounds success p.childTick
        (by simpa only [seed, step, ExpanderLoopPhase.child] using openState)
        (by simpa only [seed, step, ExpanderLoopPhase.child] using live)
        (by simpa only [seed, step, ExpanderLoopPhase.child, ExpanderLoopPhase.program, mode, if_true] using yielded)
    rw [seed, step] at support quality size charge
    exact ⟨support, by simpa only [mode, if_true, ExpanderLoopPhase.child] using size, Or.inr quality,
      ⟨first.work, init.trans (le_max_right _ _), charge.trans (le_max_right _ _)⟩⟩

/-- The hypothetical virtual strategy stays fixed across activations of
one birth. Taking the next child checkpoint therefore reuses the same
standalone resource and quality theorems. -/
theorem expanderLoop_continuedPrivateFacts {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p) (clean : x.clean tapes)
    (deleted : ExpanderLoopDeletion x tapes tick firstWork id)
    (activated : ExpanderLoopActivation x tapes tick id p q mounted stores) :
    ExpanderLoopPrivateFacts q tapes :=
  expanderLoop_privateFacts clean
    (fun mode => by rw [activated.slot, activated.birth]; exact ready.birthObserved (activated.mode.symm.trans mode))
    (activated.birth.symm ▸ ready.birthValid) (activated.birth.symm ▸ ready.birthUnit)
    (activated.childGraph.symm ▸ deleted.valid) activated.childDone activated.childLive activated.childYield

theorem expanderLoop_firstFrame {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes)
    (inputs : ExpanderInputs x.n x.phi x.rho p.birth)
    {k : ℕ} (q : ExpanderLoopPhase x) (same : q = {p with childTick := k})
    (opened : (q.child tapes).done = false) (live : (q.child tapes).machine.halted = false)
    (yielded : q.program[(q.child tapes).machine.pc]? = some .yield)
    (first : (q.child tapes).outputs = []) :
    let o : Snapshot := ⟨p.birth, readOutput (q.child tapes).machine, (q.child tapes).work + 1⟩
    ExpanderPhaseFrame x.n x.phi x.rho x.eta o ∧
      ReweightedSubgraph x.n o.G o.H ∧ ((o.H.length : ℝ) ≤
        if p.sampled then sizeBudget x.childBudget x.n p.birth.length x.eta else p.birth.length) ∧
      ∃ v : ℕ,
        (v : ℝ) ≤ max ((11 + 22 * p.birth.length : ℕ) : ℝ) (initBudget x.childBudget x.n p.birth.length x.eta) ∧
        (o.work : ℝ) - v ≤ max 0 (updateBudget x.childBudget p.birth.length 0 x.eta) := by
  subst q
  let phase : ExpanderLoopPhase x := {p with childTick := k}
  change (phase.child tapes).outputs = [] at first
  have count : (phase.child tapes).outputs.length = p.seed.outputs.length := by rw [first]; rfl
  have graph : (phase.child tapes).G = p.birth :=
    expanderGraph_of_sameOutputCount p.program x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.seed k count
  have resource := expanderLoop_privateFacts (p := phase) clean fresh.observed fresh.valid fresh.unit
    (graph.symm ▸ fresh.valid) opened live yielded
  obtain ⟨support, size, quality, work⟩ := resource
  rw [graph] at support size quality
  rw [first, List.length_nil, Nat.mul_zero, Nat.cast_zero] at work
  refine ⟨expanderLoop_snapshot (birth := p.birth) fresh.valid inputs fresh.valid inputs
    (List.Sublist.refl p.birth) ?_, support, size, work⟩
  rcases quality with exactOut | additive
  · exact Or.inl exactOut
  · exact Or.inr ⟨by change p.birth.length ≤ 2*p.birth.length; omega,
      initialMaxDegree_nonneg x.n p.birth, additive⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- The installed graph has its own birth-relative child certificate.
The outer work budget pays for the boot block and the integration of
the child's virtual checkpoint into the public machine. -/
theorem expanderLoop_initialReady {x : ExpanderLoopInput} {tapes : x.Tapes}
    (hEta : x.eta = phaseAccuracy x.D x.q (2 + ((max 2 x.m).log2 : ℝ)) x.eps)
    (valid : ValidGraph x.n x.graph) (inputs : ExpanderInputs x.n x.phi x.rho x.graph)
    (capacity : x.graph.length ≤ x.m) (clean : x.clean tapes)
    (sizeOfSampled : sizeBudget x.childBudget x.n x.graph.length x.eta ≤ sizeBudget x.budget x.n x.m x.eps)
    (sizeOfExact : (x.n : ℝ) ≤ sizeBudget x.budget x.n x.m x.eps)
    (initCover :
      let boot := 10 + (64 + 8 * x.bits + 26 * x.graph.length +
        (16 + ((expanderAccuracyForBootCode x.D x.q).length + (5 * x.bits + 10)))) + 11
      (boot : ℝ) + (103 * ((x.bits : ℝ) + 2) ^ 2) *
        (max ((11 + 22 * x.graph.length : ℕ) : ℝ) (initBudget x.childBudget x.n x.graph.length x.eta) +
          max 0 (updateBudget x.childBudget x.graph.length 0 x.eta)) ≤
      initBudget x.budget x.n x.m x.eps)
    (updateAtZero : 0 ≤ updateBudget x.budget x.m 0 x.eps) :
    ∃ tick firstWork p, ExpanderLoopReady x tapes tick firstWork p ∧ ExpanderLoopInitialData tapes tick firstWork p := by
  obtain ⟨start, p, fresh, graph, outputs, slot, bootWork, choice, header⟩ :=
    expanderLoop_initialFresh x tapes hEta valid inputs.1 capacity
  have sameInput : ExpanderInputs x.n x.phi x.rho p.birth := graph.symm ▸ inputs
  have balance : p.birth.length + (x.run tapes start).1.outputs.length = x.graph.length := by
    simp only [graph, outputs, List.length_nil, Nat.add_zero]
  obtain ⟨finish, firstWork, next, _, finalGraph, ready, passage⟩ :=
    expanderLoop_freshReady fresh clean choice.1 sameInput balance (by
      intro k finish q liveGraph publishedPrefix out done live yielded childPrefix work virtual time
      obtain ⟨frame, support, size, vFirst, vInit, vUpdate⟩ :=
        expanderLoop_firstFrame fresh clean sameInput q rfl done live yielded childPrefix
      have noPrevious : (x.run tapes finish).1.outputs = [] := publishedPrefix.trans outputs
      have privateBound : ((k + 1 : ℕ) : ℝ) ≤
          max ((11 + 22 * p.birth.length : ℕ) : ℝ) (initBudget x.childBudget x.n p.birth.length x.eta) +
            max 0 (updateBudget x.childBudget p.birth.length 0 x.eta) := by
        rw [virtual] at vUpdate
        linarith
      have scaled := mul_le_mul_of_nonneg_left privateBound
        (show 0 ≤ 103 * ((x.bits : ℝ) + 2) ^ 2 by positivity)
      have timeReal := (show (((finish - start) + 1 : ℕ) : ℝ) ≤
          (103 * ((x.bits : ℝ) + 2) ^ 2) * ((k + 1 : ℕ) : ℝ) by exact_mod_cast time)
      have init := initCover
      have paid : (((x.run tapes finish).1.work + 1 : ℕ) : ℝ) ≤ initBudget x.budget x.n x.m x.eps := by
        rw [work, Nat.add_assoc, Nat.cast_add, bootWork]
        rw [graph] at scaled
        linarith
      have outSize : ((readOutput (q.child tapes).machine).length : ℝ) ≤ sizeBudget x.budget x.n x.m x.eps := by
        cases mode : p.sampled
        · have sparse : p.birth.length ≤ x.n := by
            have := choice.2
            rw [mode] at this
            exact Nat.le_of_not_gt (of_decide_eq_false this.symm)
          exact (by simpa only [mode, Bool.false_eq_true, if_false] using size :
            ((readOutput (q.child tapes).machine).length : ℝ) ≤ p.birth.length).trans
              ((by exact_mod_cast sparse : (p.birth.length : ℝ) ≤ x.n).trans sizeOfExact)
        · simp only [mode, if_true, graph] at size
          exact size.trans sizeOfSampled
      refine ⟨(x.run tapes finish).1.work + 1, paid, Or.inr ⟨noPrevious, rfl⟩, ?_,
        ?_⟩
      · intro j o found
        simp [noPrevious] at found
      · rw [noPrevious, List.length_nil]
        exact ⟨liveGraph.symm ▸ sameInput,
          by simpa only [ExpanderPhaseFrame, liveGraph, out] using frame,
          by simpa only [liveGraph, out] using support,
          by rwa [out], by rw [sub_self]; exact updateAtZero⟩)
  have empty : (x.run tapes finish).1.outputs = [] := passage.outputs.trans outputs
  have work : firstWork = (x.run tapes finish).1.work + 1 := by
    rcases ready.first with found | ⟨_, h⟩
    · simp [empty] at found
    · exact h
  exact ⟨finish, firstWork, next, ready, passage.birth.trans graph,
    (congrArg Fin.val passage.slot).trans slot,
    by rw [passage.sampled, passage.birth]; exact choice.2,
    empty, work, passage.childOutputs, passage.childWork,
    finalGraph.trans passage.birth.symm, start, p, fresh, header, passage⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

def yieldAddress : OnlineInstruction × ℕ → Option ℕ
  | (.yield, pc) => some pc
  | _ => none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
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

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- Supplying the sampler coefficient does not change the edge-export
scan. The scan reads the graph, its flags, and its own control registers. -/
def expanderScanParameters (s : ArithmeticState) (c : ℝ) : ArithmeticState :=
  {s with rr := Function.update (Function.update s.rr 2001 0) 2000 c}

def scanLow (i : ℕ) : Prop := i < 2000

def expanderScanSafe : ArithmeticInstruction → Prop
  | .realLoad i _ | .realStore _ i | .realConst i _ => scanLow i
  | .realBranch i j _ _ => scanLow i ∧ scanLow j
  | .realAdd i j k | .realSub i j k | .realMul i j k | .realDiv i j k =>
      scanLow i ∧ scanLow j ∧ scanLow k
  | _ => True

private instance (op : ArithmeticInstruction) : Decidable (expanderScanSafe op) := by
  cases op <;> simp only [expanderScanSafe, scanLow] <;> infer_instance

theorem expanderScanParameters_step (P : List ArithmeticInstruction)
    (safe : ∀ op ∈ P, expanderScanSafe op) (s : ArithmeticState) (c : ℝ) :
    arithmeticStep P (expanderScanParameters s c) = expanderScanParameters (arithmeticStep P s) c := by
  cases halted : s.halted
  · cases fetch : P[s.pc]? with
    | none => simp [arithmeticStep, expanderScanParameters, halted, fetch]
    | some op =>
      have h := safe op (List.mem_of_getElem? fetch)
      have lo (i : ℕ) (hi : scanLow i) : i ≠ 2000 ∧ i ≠ 2001 := by unfold scanLow at hi; omega
      have read (i : ℕ) (hi : scanLow i) : (expanderScanParameters s c).rr i = s.rr i := by
        obtain ⟨a, b⟩ := lo i hi
        simp [expanderScanParameters, Function.update_of_ne a, Function.update_of_ne b]
      have commute (i : ℕ) (hi : scanLow i) (v : ℝ) :
          Function.update (expanderScanParameters s c).rr i v =
            Function.update (Function.update (Function.update s.rr i v) 2001 0) 2000 c := by
        obtain ⟨a, b⟩ := lo i hi
        simp only [expanderScanParameters]
        funext j
        by_cases atI : j = i
        · subst j; simp [Function.update_apply, a, b]
        · simp [Function.update_apply, atI]
      cases op <;> simp only [expanderScanSafe] at h
      all_goals
        try have first := h.1
        try have second := h.2
        try have second := h.2.1
        try have third := h.2.2
        simp_all [arithmeticStep, expanderScanParameters] <;> (try split) <;> rfl
  · simp [arithmeticStep, expanderScanParameters, halted]

theorem expanderScanParameters_iterate (P : List ArithmeticInstruction)
    (safe : ∀ op ∈ P, expanderScanSafe op) (s : ArithmeticState) (c : ℝ) (ticks : ℕ) :
    (arithmeticStep P)^[ticks] (expanderScanParameters s c) =
      expanderScanParameters ((arithmeticStep P)^[ticks] s) c := by
  induction ticks with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, expanderScanParameters_step P safe]

/-- Read the scan certificate belonging to this precise private yield
from the accepted good-tape event. -/
theorem expanderLoop_scanCertificate {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (activated : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (clean : x.clean tapes) (sampled : q.sampled = true) (dense : x.n < q.birth.length)
    (unclipped : budgetSamplingRate x.childStrength q.birth.length x.eta
      (initialMaxDegree x.n q.birth) ≠ 1) :
    let child := q.child tapes
    let seed := {child.machine with pc := 0}
    let alloc := (arithmeticStep expanderScanAllocateCode)^[14] seed
    child.machine.pc = 1270 ∧
    ∃ ticks ≤ 29 * q.birth.length + 15,
      let t := (arithmeticStep expanderRestartScanCode)^[ticks] seed
      t.pc = 43 ∧ t.halted = false ∧
        t.nr 25 = alloc.nr 17 + 3 + 3 * child.G.length ∧
        t.nr 26 = alloc.nr 18 + 1 + child.G.length ∧
        ExpanderScanBuffer t.nm t.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) child.G := by
  let rawRun i := interaction (sampledRefreshProgram x.childStrength) x.n q.birth.length 0 q.birth.length
    x.eta q.birth true (q.response tapes) (tapes q.slot) i
  let raw := rawRun q.childTick
  let c : ℝ := (10000 * x.childStrength : ℕ)
  have transport : q.child tapes = supplyRealParameter 2000 c (supplyRealParameter 2001 0 raw) :=
    q.sampledRun tapes sampled q.childTick
  have seen : expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy q.slot tapes =
      (true, initialNatInput x.n q.birth.length q.birth) := by
    rw [activated.slot, activated.birth]
    exact ready.birthObserved (activated.mode.symm.trans sampled)
  obtain ⟨_, certificate⟩ := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
    x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph q.birth
    x.strategy q.slot tapes seen (activated.birth.symm ▸ ready.birthValid)
    (activated.birth.symm ▸ ready.birthUnit) (clean q.slot)
  obtain ⟨stop, finished, scans⟩ := certificate ⟨dense, unclipped⟩
  have opened : raw.done = false := (congrArg InteractionState.done transport).symm.trans activated.childDone
  have alive : raw.machine.halted = false :=
    (congrArg (fun s : InteractionState => s.machine.halted) transport).symm.trans activated.childLive
  have early : q.childTick < stop := by
    by_contra! later
    have fixed : rawRun q.childTick = rawRun stop :=
      interaction_after_inactive (sampledRefreshProgram x.childStrength) x.n q.birth.length 0 q.birth.length
        x.eta q.birth true (q.response tapes) (tapes q.slot) later (Or.inl finished)
    change (rawRun q.childTick).done = false at opened
    change (rawRun stop).done = true at finished
    rw [fixed, finished] at opened
    exact Bool.noConfusion opened
  have fetched : (sampledRefreshProgram x.childStrength)[raw.machine.pc]? = some .yield := by
    apply expanderConfiguredYield_to_raw
    simpa only [transport, supplyRealParameter, ExpanderLoopPhase.program, sampled, if_true] using activated.childYield
  obtain ⟨pc, ticks, time, scanPC, scanLive, cursorN, cursorR, buffer⟩ :=
    scans q.childTick early opened alive fetched
  let seed : ArithmeticState := {raw.machine with pc := 0}
  have allocate := expanderScanParameters_iterate expanderScanAllocateCode (by decide) seed c 14
  have scan := expanderScanParameters_iterate expanderRestartScanCode (by decide) seed c ticks
  dsimp only
  rw [transport]
  refine ⟨pc, ticks, time, ?_⟩
  change let t := (arithmeticStep expanderRestartScanCode)^[ticks] (expanderScanParameters seed c)
    let a := (arithmeticStep expanderScanAllocateCode)^[14] (expanderScanParameters seed c)
    t.pc = 43 ∧ t.halted = false ∧
      t.nr 25 = a.nr 17 + 3 + 3 * raw.G.length ∧ t.nr 26 = a.nr 18 + 1 + raw.G.length ∧
      ExpanderScanBuffer t.nm t.rm (a.nr 17 + 3) (a.nr 18 + 1) raw.G
  rw [scan, allocate]
  exact ⟨scanPC, scanLive, cursorN, cursorR, buffer⟩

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

theorem expanderLoop_retainedQuality {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (activation : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (clean : x.clean tapes) (eta : 0 < x.eta)
    (dense : q.sampled = true → x.n < q.birth.length)
    (keep : ¬q.retires (x.run tapes q.callbackTick).1) :
    (readOutput (q.child tapes).machine).Perm (q.child tapes).G ∨
      (q.birth.length ≤ 2 * (q.child tapes).G.length ∧ 0 ≤ initialMaxDegree x.n q.birth ∧
        opNorm (laplacian x.n (readOutput (q.child tapes).machine) - laplacian x.n (q.child tapes).G) ≤
          x.eta * initialMaxDegree x.n q.birth) := by
  have bounds := expanderLoop_continuedPrivateFacts ready clean deletion activation
  cases sampled : q.sampled
  · let raw := interaction exactStorageOnlineProgram x.n q.birth.length 0 q.birth.length x.eta q.birth
      true (q.response tapes) (tapes q.slot) q.childTick
    have eq : q.child tapes = supplyRealParameter 2000 ((10000*x.childStrength : ℕ) : ℝ) raw :=
      q.exactRun tapes sampled q.childTick
    have yielded : exactStorageOnlineProgram[raw.machine.pc]? = some .yield := by
      simpa only [eq, supplyRealParameter, ExpanderLoopPhase.program, sampled, Bool.false_eq_true, if_false]
        using activation.childYield
    left
    rw [eq]
    exact (expanderExactCheckpoint x.n q.birth.length q.birth.length x.eta q.birth (q.response tapes)
      (tapes q.slot) (activation.birth.symm ▸ ready.birthValid) (activation.birth.symm ▸ ready.birthUnit)
      q.childTick ((congrArg InteractionState.done eq).symm.trans activation.childDone)
      ((congrArg (fun s : InteractionState => s.machine.halted) eq).symm.trans activation.childLive) yielded).2.1
  · by_cases clip : budgetSamplingRate x.childStrength q.birth.length x.eta (initialMaxDegree x.n q.birth) = 1
    · exact Or.inl (expanderLoop_clippedAtCallback sampled (activation.birth.symm ▸ ready.birthValid)
        (activation.birth.symm ▸ ready.birthUnit) eta clip activation.childDone activation.childLive activation.childYield).1
    · obtain ⟨pc, _⟩ := expanderLoop_scanCertificate ready activation clean sampled (dense sampled) clip
      have target := (expanderLoop_sampledTarget_iff tapes sampled activation.childYield).mpr pc
      rw [← activation.saved] at target
      have half : q.birth.length ≤ 2 * (q.child tapes).G.length := by
        by_contra! smaller
        apply keep
        exact ⟨sampled, target, by rwa [activation.graph, ← activation.childGraph]⟩
      rcases bounds.quality with exactOut | additive
      · exact Or.inl exactOut
      · exact Or.inr ⟨half, initialMaxDegree_nonneg x.n q.birth, additive⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

theorem expanderLoop_liveCounter {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (control : ExpanderLoopMachineCheckpoint tapes tick p)
    (activated : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (eta : 0 < x.eta) (sampled : q.sampled = true)
    (dispatch : expanderCoordinatorClippedTarget x.D x.q x.strength < (x.run tapes q.callbackTick).1.machine.nr 54) :
    (x.run tapes q.callbackTick).1.machine.nr 60 = (x.run tapes tick).1.G.length := by
  have unclipped : budgetSamplingRate x.childStrength q.birth.length x.eta (initialMaxDegree x.n q.birth) ≠ 1 := by
    intro clip
    have cert := expanderLoop_clippedAtCallback sampled (activated.birth.symm ▸ ready.birthValid)
      (activated.birth.symm ▸ ready.birthUnit) eta clip activated.childDone activated.childLive activated.childYield
    exact cert.2 (activated.saved ▸ dispatch)
  have prior : budgetSamplingRate x.childStrength p.birth.length x.eta (initialMaxDegree x.n p.birth) ≠ 1 := by
    rwa [activated.birth] at unclipped
  exact (activated.runFrame.control 60 (by decide)).trans
    ((activated.registers 60 (by decide)).trans (control.clippedCount (activated.mode.symm.trans sampled) prior))

theorem expanderLoop_nextControl {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (control : ExpanderLoopMachineCheckpoint tapes tick p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks (q.retires (x.run tapes q.callbackTick).1))
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q)
    (clean : x.clean tapes)
    (sublist : (x.run tapes (tick+1)).1.G.Sublist (x.run tapes tick).1.G)
    (preserved : ∀ slot : Fin (x.slots+1), q.slot.val < slot.val → ExpanderUnusedSlot q tapes finish slot)
    (support : RegistersSupported expanderRestartRegisters (activeChildState (x.run tapes finish).1.machine 0)) :
    ExpanderLoopMachineCheckpoint tapes finish q := by
  have regs j (h : j = 56 ∨ j = 57) :
      (x.run tapes finish).1.machine.nr j = (x.run tapes tick).1.machine.nr j :=
    (replay.fields j (by omega)).trans
      ((d.registers j (by omega) (by omega) (by omega)).trans
        ((a.runFrame.control j (by omega)).trans (a.registers j (by simp; omega))))
  refine ⟨by rw [a.mode, a.birth]; exact control.selected, a.birth.symm ▸ control.written, ?_,
    by rw [replay.graph, a.birth]; exact sublist.trans control.retained,
    by rw [a.slot, a.birth]; exact control.slotAtMost,
    (regs 57 (by decide)).trans control.location, (regs 56 (by decide)).trans control.floor,
    ?_, preserved, support⟩
  · intro sampled unclipped
    have dense : x.n < q.birth.length := by
      rw [a.mode, control.selected, ← a.birth] at sampled
      exact of_decide_eq_true sampled
    obtain ⟨pc, _⟩ := expanderLoop_scanCertificate ready a clean sampled dense unclipped
    have place := (expanderLoop_sampledTarget_iff tapes sampled a.childYield).mpr pc
    rw [← a.saved] at place
    rw [replay.fields 60 (by decide), d.keptCount a.flag
      (by simpa only [ExpanderLoopPhase.callback, sampled, if_true] using a.pc) place,
      replay.graph, a.graph]
  · rw [regs 57 (by decide)]
    have loc : 3 * q.birth.length < (x.run tapes tick).1.machine.nr 57 := by
      rw [control.location, a.birth]
      have := ready.birthCapacity
      omega
    have low : (x.run tapes tick).1.machine.nr 57 < (x.run tapes mounted).1.machine.nr 56 := by
      rw [a.registers 56 (by decide), control.location, control.floor]
      omega
    exact (replay.outside _ loc).2.trans ((congrFun d.real _).trans
      ((a.runFrame.realCell _ low).trans ((congrFun a.realPrefix _).trans control.coefficient)))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def expanderStartupSeed (D q K : ℕ) : OnlineProgram :=
  let A := expanderCoordinatorAddresses D q K
  expanderLocalCapacity.map .core ++ expanderSeedPhaseCode.map .core ++
    [expanderSelectChild A.exactChild A.sampledChild]

@[irreducible] private def expanderStartupProgram (D q K : ℕ) : OnlineProgram :=
  expanderDenseBootstrap (expanderInitialDispatch 10 10) (expanderStartupSeed D q K)
    D q K (expanderCoordinatorAddresses D q K).initialization

theorem expanderCompiled_prefix (front child suffix : OnlineProgram) (callback : ℕ) :
    front <+: compiledSchedulerChild front callback child suffix := by
  unfold compiledSchedulerChild
  exact List.prefix_append _ _ |>.trans (List.prefix_append _ _) |>.trans (List.prefix_append _ _)

theorem expanderStartup_prefix (D q K : ℕ) :
    expanderStartupProgram D q K <+: expanderCoordinatorProgram D q K := by
  unfold expanderStartupProgram expanderStartupSeed
  have shape (pre seed : OnlineProgram) (start : ℕ) :
      expanderDenseBootstrap pre seed D q K start = expanderDenseBootstrap pre [] D q K start ++ seed := by
    simp only [expanderDenseBootstrap, List.append_assoc, List.append_nil]
  rw [shape]
  unfold expanderCoordinatorProgram expanderCoordinatorAddresses expanderCoordinatorAssembly
  dsimp only
  exact (expanderCompiled_prefix _ _ _ _).trans
    ((expanderCompiled_prefix _ _ _ _).trans (expanderCompiled_prefix _ _ _ _))

theorem expanderStartup_length (D q K : ℕ) :
    (expanderStartupProgram D q K).length = (expanderCoordinatorAddresses D q K).sampledChild := by
  unfold expanderStartupProgram expanderStartupSeed expanderCoordinatorAddresses expanderCoordinatorAssembly
  dsimp only
  simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
    List.length_nil, schedulerBootCode_length, Nat.add_assoc, Nat.add_zero, Nat.zero_add,
    List.length_cons]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def expanderSlotIncrement : OnlineInstruction → Prop
  | .core (.natAdd d x y) => d = 1 ∧ x = 1 ∧ y = 8
  | _ => False

/-- Only the explicit rotation may change the active slot after boot. -/
def ExpanderSlotInstruction (op : OnlineInstruction) : Prop :=
  destination op ≠ some (false, 1) ∨ expanderSlotIncrement op

theorem expanderSlotIncrement_eq {op : OnlineInstruction} (h : expanderSlotIncrement op) :
    op = .core (.natAdd 1 1 8) := by
  cases op with
  | core i =>
    cases i <;> simp_all [expanderSlotIncrement]
  | _ => simp [expanderSlotIncrement] at h

theorem expanderContext_noSelector (atPC : ℕ) (bank store : Bool) (a v : ℕ) :
    ∀ op ∈ contextAccessBlock atPC bank store a v, destination op ≠ some (false, 1) := by
  have reloc (base : ℕ) (op : ArithmeticInstruction) :
      writtenRegister (relocateBranch base op) = writtenRegister op := by cases op <;> rfl
  have vne : childReg v ≠ 1 := by unfold childReg; omega
  intro op h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    change writtenRegister (relocateBranch atPC i) ≠ _
    rw [reloc]
    have dest := List.mem_map_of_mem (f := writtenRegister) hi
    intro written
    rw [written] at dest
    cases bank <;> cases store <;>
      simp [childContextMemoryCode, dataPrelude, dataTail, childDataAddressCode,
        registerLoadTail, contextMemoryCode, contextAddressCode, contextAccess,
        List.map_map, Function.comp_def, reloc, relocateBranch, writtenRegister, Ne.symm vne] at dest
  · cases store
    · simp at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    simp [appendStoreLogCode] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [destination, writtenRegister]

theorem expanderChildInstr_noSelector (entry : ℕ → ℕ) (callback pc : ℕ) (op : OnlineInstruction) :
    ∀ ins ∈ schedulerChildOp entry callback pc op, destination ins ≠ some (false, 1) := by
  have child (j : ℕ) : childReg j ≠ 1 := by unfold childReg; omega
  have input (bank : Bool) (reg len dst addr : ℕ) :
      ∀ ins ∈ (virtualReadCode bank (entry pc) reg len dst addr).map .core,
        destination ins ≠ some (false, 1) := by
    intro ins h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    cases bank <;> simp [virtualReadCode] at hi <;>
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [destination, writtenRegister, child]
  intro ins h
  cases op with
  | core c =>
    cases c <;> simp only [schedulerChildOp, compileChildOp] at h
    all_goals first
      | exact expanderContext_noSelector _ _ _ _ _ ins h
      | (rcases List.mem_singleton.mp h with rfl; simp [destination, writtenRegister, child])
  | inputNat dst addr => exact input false 17 21 dst addr ins h
  | inputReal dst addr => exact input true 18 22 dst addr ins h
  | updateNat dst addr => exact input false 19 23 dst addr ins h
  | updateReal dst addr => exact input true 20 24 dst addr ins h
  | uniform dst =>
    rcases List.mem_singleton.mp h with rfl
    simp [destination]
  | yield =>
    simp only [schedulerChildOp, childPauseCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [destination, writtenRegister]

theorem expanderChildBody_slot (lower start callback : ℕ) (P : OnlineProgram)
    (placed : lower ≤ start) (after : lower ≤ callback) :
    ∀ op ∈ childBody start callback P, SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op := by
  intro op h
  refine ⟨childBodyTargets lower start callback P placed after op h, Or.inl ?_⟩
  simp only [childBody, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · unfold blocks at h
    obtain ⟨ops, hOps, belongs⟩ := List.mem_flatten.mp h
    obtain ⟨i, _, eq⟩ := List.mem_mapIdx.mp hOps
    rw [← eq] at belongs
    exact expanderChildInstr_noSelector _ _ _ _ _ belongs
  · simp [destination, writtenRegister]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPlace_slot (A : List ArithmeticInstruction) {lower base : ℕ}
    (placed : lower ≤ base)
    (writes : ∀ op ∈ A, destination (.core op) ≠ some (false, 1)) :
    ∀ op ∈ expanderCoreAt base A, SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op := by
  intro op h
  refine ⟨coreAt_targets placed A op h, Or.inl ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  have eq : writtenRegister (relocateBranch base a) = writtenRegister a := by cases a <;> rfl
  simpa only [destination, eq] using writes a ha

theorem expanderRestore_noSelector (base : ℕ) (regs : List (Bool × ℕ)) :
    ∀ op ∈ (restoreChildRegistersCode base regs).map OnlineInstruction.core,
      destination op ≠ some (false, 1) := by
  induction regs generalizing base with
  | nil => simp [restoreChildRegistersCode]
  | cons p rs ih =>
    obtain ⟨bank, r⟩ := p
    intro op h
    simp only [restoreChildRegistersCode, List.map_append, List.mem_append] at h
    rcases h with block | rest
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp block
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      have eq b (op : ArithmeticInstruction) :
          writtenRegister (relocateBranch b op) = writtenRegister op := by cases op <;> rfl
      change writtenRegister (relocateBranch base a) ≠ _
      rw [eq]
      have dst : childReg r ≠ 1 := by unfold childReg; omega
      intro hw
      have m := List.mem_map_of_mem (f := writtenRegister) ha
      rw [hw] at m
      cases bank <;> simp [registerLoadCode, registerLoadPrelude, registerLoadTail,
        contextMemoryCode, contextAddressCode, contextAccess, List.map_map,
        Function.comp_def, eq, relocateBranch, writtenRegister, Ne.symm dst] at m
    · exact ih _ _ rest

theorem expanderResume_noSelector (base : ℕ) (targets : List ℕ) :
    ∀ op ∈ (resumeDispatchCode base targets).map OnlineInstruction.core,
      destination op ≠ some (false, 1) := by
  induction targets generalizing base with
  | nil => simp [resumeDispatchCode, destination, writtenRegister]
  | cons target rest ih =>
    intro op h
    simp only [resumeDispatchCode, List.map_append, List.mem_append] at h
    rcases h with here | rest
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with rfl | rfl | rfl <;> simp [destination, writtenRegister]
    · exact ih _ _ rest

theorem expanderPublish_slot (lower base resume : ℕ)
    (placed : lower ≤ base) (after : lower ≤ resume) :
    ∀ op ∈ expanderPhasePublish base resume,
      SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op := by
  intro op h
  simp only [expanderPhasePublish, List.mem_append, List.mem_singleton] at h
  rcases h with (((rfl | rd) | deletion) | reset) | rfl
  · exact ⟨trivial, Or.inl (by decide)⟩
  · simp [expanderReadDeletion] at rd
    rcases rd with rfl | rfl <;> exact ⟨trivial, Or.inl (by decide)⟩
  · have cert : ∀ a ∈ childDeletionCode, SchedulerTargetsAtLeast lower (.core a) ∧
          ExpanderSlotInstruction (.core a) := by
      simp [childDeletionCode, SchedulerTargetsAtLeast, ExpanderSlotInstruction, expanderSlotIncrement, destination, writtenRegister]
    obtain ⟨i, mi, rfl⟩ := List.mem_map.mp deletion
    exact cert _ mi
  · exact expanderPlace_slot expanderDeliveryResetCode (by omega) (by decide) _ reset
  · exact ⟨after, Or.inl (by simp [destination, writtenRegister])⟩

theorem expanderRestart_slot (lower base exactEntry sampledEntry : ℕ)
    (regs : List (Bool × ℕ)) (placed : lower ≤ base)
    (exactIn : lower ≤ exactEntry) (sampledIn : lower ≤ sampledEntry) :
    ∀ op ∈ expanderRestartContinuation base exactEntry sampledEntry regs,
      SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op := by
  let rows := expanderCoreAt base expanderRestartCopyCode
  let header := expanderCoreAt (base + rows.length) expanderRestartHeaderCode
  let setup := rows ++ header ++ expanderClearLimit.map OnlineInstruction.core
  let clear := expanderCoreAt (base + setup.length) expanderClearOutputCode
  let rotate := setup ++ clear ++ expanderRotatePhase.map OnlineInstruction.core
  let restore := restoreChildRegistersCode (base + rotate.length) regs
  simp only [expanderRestartContinuation]
  change ∀ op ∈ rotate ++ restore.map .core ++
    expanderCoreAt (base + rotate.length + restore.length) storeLogArenaCode ++
    expanderRestoreCoefficient.map .core ++ expanderSeedPhaseCode.map .core ++
      [expanderSelectChild exactEntry sampledEntry], _
  simp only [rotate, setup, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact expanderPlace_slot _ placed (by decide)
  · exact expanderPlace_slot _ (by omega) (by decide)
  · simp [expanderClearLimit, SchedulerTargetsAtLeast, ExpanderSlotInstruction, destination, writtenRegister]
  · exact expanderPlace_slot _ (by omega) (by decide)
  · simp [expanderRotatePhase, SchedulerTargetsAtLeast, ExpanderSlotInstruction, expanderSlotIncrement, destination, writtenRegister]
  · intro op h
    exact ⟨restoreRegisters_targets _ _ _ (by omega) op h, Or.inl (expanderRestore_noSelector _ _ op h)⟩
  · exact expanderPlace_slot _ (by omega) (by decide)
  · simp [expanderRestoreCoefficient, SchedulerTargetsAtLeast, ExpanderSlotInstruction, destination, writtenRegister]
  · simp [expanderSeedPhaseCode, SchedulerTargetsAtLeast, ExpanderSlotInstruction, destination, writtenRegister]
  · refine ⟨?_, fun _ => trivial⟩
    exact ⟨show lower ≤ exactEntry ∧ lower ≤ sampledEntry from ⟨exactIn, sampledIn⟩,
      Or.inl (by simp [expanderSelectChild, destination, writtenRegister])⟩

/-- The post-boot suffix stays in the linked children and coordinator,
and only the rotation instruction writes the slot register. -/
theorem expanderCoordinator_slotSuffix (D q K : ℕ) :
    ∃ front tail : OnlineProgram, front.length = (expanderCoordinatorAddresses D q K).sampledChild ∧
      expanderCoordinatorProgram D q K = front ++ tail ∧
      ∀ op ∈ tail, SchedulerTargetsAtLeast front.length op ∧ ExpanderSlotInstruction op := by
  unfold expanderCoordinatorProgram expanderCoordinatorAddresses expanderCoordinatorAssembly
  dsimp only
  let sampled := configurableAdditiveProgram 2000 2001
  let exactChild := exactStorageOnlineProgram
  let scan := expanderRestartScanChild
  let init := (expanderDenseBootstrap (expanderInitialDispatch 10 10) [] D q K 0).length
  let lo := init + (expanderLocalCapacity.length + expanderSeedPhaseCode.length + 1)
  let ex := schedulerChildEntry lo sampled sampled.length + 1
  let sc := schedulerChildEntry ex exactChild exactChild.length + 1
  let cb := schedulerChildEntry sc scan scan.length + 1
  let disp := cb + 4
  let replay := disp + expanderCoordinatorDispatchCode.length + 3
  let output := replay + expanderPrepareReplayCode.length
  let pub := output + expanderOutputLogCode.length
  let resume := pub + (expanderPhasePublish 0 0).length
  let targets := expanderResumeTargets lo sampled ++ expanderResumeTargets ex exactChild
  let restart := resume + (resumeDispatchCode resume targets).length
  let clipped := schedulerChildEntry lo sampled ((exactEntryPrefix 0).length + exactStorageYieldAddress + 1)
  let front := expanderDenseBootstrap (expanderInitialDispatch 10 10) [] D q K init ++
    (expanderLocalCapacity.map .core ++ expanderSeedPhaseCode.map .core ++ [expanderSelectChild ex lo])
  let callback : OnlineProgram := [.core (.natConst 8 clipped), .core (.natBranch 54 8 replay (cb+2))] ++
    expanderPhaseCallback replay disp
  let dispatch := expanderCoreAt disp expanderCoordinatorDispatchCode ++
    [.core (.jump replay), .core (.jump sc), .core (.jump sc)]
  let publish := expanderCoreAt replay expanderPrepareReplayCode ++
    expanderCoreAt output expanderOutputLogCode ++ expanderPhasePublish pub resume
  let resumeBlock := (resumeDispatchCode resume targets).map OnlineInstruction.core
  let tail := childBody lo cb sampled ++ childBody ex replay exactChild ++ childBody sc restart scan ++
    callback ++ dispatch ++ publish ++ resumeBlock ++
    expanderRestartContinuation restart ex lo (switchRegistersWithStrength (exactChild ++ scan) sampled)
  have frontLen : front.length = lo := by
    simp [front, lo, init, expanderDenseBootstrap, embedCoreBlock, schedulerBootCode_length,
      List.length_append, Nat.add_assoc]
  have exGE : lo ≤ ex := by unfold ex schedulerChildEntry; omega
  have scGE : ex ≤ sc := by unfold sc schedulerChildEntry; omega
  have cbGE : sc ≤ cb := by unfold cb schedulerChildEntry; omega
  have replayGE : cb ≤ replay := by dsimp [replay, disp]; omega
  have resumeGE : replay ≤ resume := by dsimp [resume, pub, output]; omega
  have restartGE : resume ≤ restart := Nat.le_add_right _ _
  have lex : lo ≤ sc := exGE.trans scGE
  have lcb : lo ≤ cb := lex.trans cbGE
  have lr : lo ≤ replay := lcb.trans replayGE
  have lresume : lo ≤ resume := lr.trans resumeGE
  refine ⟨front, tail, frontLen, ?_, ?_⟩
  · change compiledSchedulerChild
      (compiledSchedulerChild (compiledSchedulerChild front cb sampled []) replay exactChild [])
      restart scan (callback ++ dispatch ++ publish ++ resumeBlock ++ _) = front ++ tail
    have first : (compiledSchedulerChild front cb sampled []).length = ex := by
      simp only [expanderCompiledChild_length, frontLen, List.length_nil, Nat.add_zero, ex]
    have second : (compiledSchedulerChild (compiledSchedulerChild front cb sampled []) replay exactChild []).length = sc := by
      simp only [expanderCompiledChild_length, first, List.length_nil, Nat.add_zero, sc]
    have link (leading child suffix : OnlineProgram) (callback : ℕ) :
        compiledSchedulerChild leading callback child suffix =
          leading ++ childBody leading.length callback child ++ suffix := by
      simp only [compiledSchedulerChild, childBody, List.append_assoc]
    rw [link, second]
    rw [link, first, List.append_nil]
    rw [link, frontLen, List.append_nil]
    simp only [tail, List.append_assoc]
    rfl
  rw [frontLen]
  simp only [tail, List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact expanderChildBody_slot _ _ _ _ le_rfl lcb
  · exact expanderChildBody_slot _ _ _ _ exGE lr
  · exact expanderChildBody_slot _ _ _ _ lex (lresume.trans restartGE)
  · simp [callback, expanderPhaseCallback, SchedulerTargetsAtLeast, ExpanderSlotInstruction,
      destination, writtenRegister, lr, show lo ≤ cb+2 by omega, show lo ≤ disp by dsimp [disp]; omega]
  · simp only [dispatch, List.forall_mem_append]
    refine ⟨expanderPlace_slot _ (by dsimp [disp]; omega) (by decide), ?_⟩
    simp [SchedulerTargetsAtLeast, ExpanderSlotInstruction, expanderSlotIncrement, destination, writtenRegister, lr, lex]
  · simp only [publish, List.forall_mem_append]
    exact ⟨⟨expanderPlace_slot _ lr (by decide), expanderPlace_slot _ (lr.trans (Nat.le_add_right _ _))
      (by decide)⟩, expanderPublish_slot _ _ _ (by dsimp [pub, output]; omega) lresume⟩
  · have targetLo : ∀ t ∈ targets, lo ≤ t := by
      intro t ht
      simp only [targets, expanderResumeTargets, List.mem_append] at ht
      rcases ht with h | h
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        simp [schedulerChildEntry]
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact exGE.trans (Nat.le_add_right _ _)
    intro op h
    exact ⟨schedulerResume_targets _ _ _ lresume targetLo op h, Or.inl (expanderResume_noSelector _ _ op h)⟩
  · exact expanderRestart_slot _ _ _ _ _ (lresume.trans restartGE) exGE le_rfl

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderSelector_online (P : OnlineProgram) (n m T lower : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : lower ≤ s.machine.pc)
    (safe : ∀ op, P[s.machine.pc]? = some op → SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op) :
    let t := onlineStep P n m 0 T eps G true S tape s
    lower ≤ t.machine.pc ∧ s.machine.nr 1 ≤ t.machine.nr 1 := by
  by_cases stop : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, stop, hPC]
  have opened := Bool.eq_false_iff.mpr (not_or.mp stop).1
  have live := Bool.eq_false_iff.mpr (not_or.mp stop).2
  cases fetch : P[s.machine.pc]? with
  | none => simpa [onlineStep, stop, fetch] using hPC
  | some op =>
    obtain ⟨targets, writes⟩ := safe op fetch
    cases op with
    | core c =>
      have f : (onlineCoreCode P)[s.machine.pc]? = some c := by simp [onlineCoreCode, fetch]
      rw [onlineStep_core_fetch P n m 0 T eps G true S tape s c opened live fetch]
      change lower ≤ (arithmeticStep (onlineCoreCode P) s.machine).pc ∧
        s.machine.nr 1 ≤ (arithmeticStep (onlineCoreCode P) s.machine).nr 1
      rcases writes with preserve | add
      · change writtenRegister c ≠ some (false, 1) at preserve
        cases c <;> simp_all [arithmeticStep, SchedulerTargetsAtLeast, writtenRegister, Function.update_apply] <;>
          (try split) <;> (try simp_all [Function.update_apply]) <;> omega
      · cases OnlineInstruction.core.inj (expanderSlotIncrement_eq add)
        simp [arithmeticStep, f, live, Function.update_apply]
        omega
    | yield =>
      simp only [onlineStep, stop, if_false, fetch]
      split <;> (try split) <;> exact ⟨hPC.trans (Nat.le_succ _), le_rfl⟩
    | inputNat d a =>
      rcases writes with keep | bad
      · have ne : 1 ≠ d := by intro h; subst d; exact keep rfl
        simp [onlineStep, stop, fetch, Function.update_apply, ne, hPC.trans (Nat.le_succ _)]
      · cases expanderSlotIncrement_eq bad
    | updateNat d a =>
      rcases writes with keep | bad
      · have ne : 1 ≠ d := by intro h; subst d; exact keep rfl
        simp [onlineStep, stop, fetch, Function.update_apply, ne, hPC.trans (Nat.le_succ _)]
      · cases expanderSlotIncrement_eq bad
    | _ => simp [onlineStep, stop, fetch, hPC.trans (Nat.le_succ _)]

theorem expanderLoop_slotStep (x : ExpanderLoopInput) (current : InteractionState × x.Tapes)
    (pastBoot : x.addresses.sampledChild ≤ current.1.machine.pc) :
    x.addresses.sampledChild ≤ (x.step current).1.machine.pc ∧
      current.1.machine.nr 1 ≤ (x.step current).1.machine.nr 1 := by
  obtain ⟨front, tail, length, layout, safe⟩ := expanderCoordinator_slotSuffix x.D x.q x.strength
  have cert op (fetch : x.program[current.1.machine.pc]? = some op) :
      SchedulerTargetsAtLeast x.addresses.sampledChild op ∧ ExpanderSlotInstruction op := by
    rw [← length]
    change (expanderCoordinatorProgram x.D x.q x.strength)[current.1.machine.pc]? = some op at fetch
    rw [layout, List.getElem?_append_right (by rwa [length])] at fetch
    exact safe _ (List.mem_of_getElem? fetch)
  unfold ExpanderLoopInput.step optionalSchedulerDraw
  split <;> exact expanderSelector_online _ _ _ _ _ _ _ _ _ current.1 pastBoot cert

theorem expanderLoop_slotForward (x : ExpanderLoopInput) (tapes : x.Tapes) {lo hi : ℕ}
    (time : lo ≤ hi) (pastBoot : x.addresses.sampledChild ≤ (x.run tapes lo).1.machine.pc) :
    x.addresses.sampledChild ≤ (x.run tapes hi).1.machine.pc ∧
      (x.run tapes lo).1.machine.nr 1 ≤ (x.run tapes hi).1.machine.nr 1 := by
  induction hi, time using Nat.le_induction with
  | base => exact ⟨pastBoot, le_rfl⟩
  | succ i _ ind =>
    rw [x.run_add, Function.iterate_one]
    obtain ⟨pc, number⟩ := expanderLoop_slotStep x (x.run tapes i) ind.1
    exact ⟨pc, ind.2.trans number⟩

theorem expanderLoop_slotAbsent {x : ExpanderLoopInput} {tapes : x.Tapes} {hi : ℕ}
    {j : Fin (x.slots+1)} (later : (x.run tapes hi).1.machine.nr 1 < j.val) :
    ∀ i ≤ hi, x.addresses.sampledChild ≤ (x.run tapes i).1.machine.pc →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ j := by
  intro i h pastBoot equal
  have before := (expanderLoop_slotForward x tapes h pastBoot).2.trans_lt later
  have valid : (x.run tapes i).1.machine.nr 1 < x.slots+1 := before.trans j.isLt
  unfold schedulerActiveSlot at equal
  rw [dif_pos valid] at equal
  exact (Nat.ne_of_lt before) (congrArg Fin.val equal)

theorem expanderLoop_afterBootAtDraw (x : ExpanderLoopInput) (s : InteractionState)
    (draw : s ∈ schedulerDrawStates x.program) :
    x.addresses.sampledChild ≤ s.machine.pc := by
  obtain ⟨r, fetch⟩ := draw.2.2
  by_contra! before
  have front := expanderStartup_prefix x.D x.q x.strength
  obtain ⟨tail, layout⟩ := front
  change (expanderCoordinatorProgram x.D x.q x.strength)[s.machine.pc]? = some (.uniform r) at fetch
  rw [← layout, List.getElem?_append_left (by rwa [expanderStartup_length])] at fetch
  have belongs := List.mem_of_getElem? fetch
  simp [expanderStartupProgram, expanderStartupSeed, expanderDenseBootstrap, embedCoreBlock,
    expanderInitialDispatch, schedulerBootCode, samplingStrengthCode, coreAt, decomposerInputSetup,
    decomposerDimensions, copyDecomposerNatCode, writeUnitWeights, expanderSelectChild] at belongs

theorem expanderLoop_afterBootAtPublic (x : ExpanderLoopInput) :
    x.addresses.sampledChild ≤ x.addresses.publication := by
  unfold ExpanderLoopInput.addresses expanderCoordinatorAddresses expanderCoordinatorAssembly
  simp only [schedulerChildEntry]
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

def ExpanderLoopLedger.initial (n birth work : ℕ) (u i r : ℝ) (hu : 0 ≤ u) :
    ExpanderLoopLedger n birth 0 work work birth 0 u i r := by
  refine ⟨[], [], 0, 0, 0, ?_, rfl, ?_, rfl, rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hu]

theorem ExpanderLoopLedger.bound
    {n initial updates firstWork work birth age : ℕ} {u i r : ℝ}
    (ledger : ExpanderLoopLedger n initial updates firstWork work birth age u i r)
    (hu : 0 ≤ u) (hi : 0 ≤ i) (hr : 0 ≤ r) :
    (work : ℝ) - firstWork ≤ (2 * u + 4 * i + r) * ((updates : ℝ) + 1) := by
  let charge : ExpanderLoopCharges n initial updates firstWork work u i r :=
    { phaseUpdates := ledger.closedUpdates ++ [age]
      replacementSizes := ledger.replacements
      updateWork := ledger.continuedWork
      initWork := ledger.replacementWork
      restartWork := ledger.coordinatorWork
      work_le := ledger.balance
      positiveBirths := ledger.positive
      denseBirths := ledger.dense
      halvedBirths := ledger.halved
      expiredDeletions := by rw [← ledger.current]; exact ledger.liveBound
      countedDeletions := by simpa only [List.sum_append, List.sum_singleton] using ledger.counted.le
      lifetimeCount := by
        rw [List.length_append, List.length_singleton]
        have := ledger.paid
        have := ledger.counted
        omega
      updateCharge := by simpa [Nat.cast_add, add_assoc] using ledger.continuations
      initCharge := ledger.initializations
      restartCharge := by rw [← ledger.current]; exact ledger.restarts }
  exact charge.bound hu hi hr

/-- Record a new cumulative continuation charge for the same birth. -/
def ExpanderLoopLedger.continue
    {n initial updates firstWork work birth age nextWork : ℕ} {u i r newCharge : ℝ}
    (old : ExpanderLoopLedger n initial updates firstWork work birth age u i r)
    (enoughDeletions : initial - birth ≤ updates + 1)
    (physical : (nextWork : ℝ) - firstWork ≤ newCharge + old.replacementWork + old.coordinatorWork)
    (virtual : newCharge ≤ u * (((old.closedUpdates.map (· + 1)).sum : ℕ) + (age + 1 : ℕ) + 1)) :
    ExpanderLoopLedger n initial (updates+1) firstWork nextWork birth (age+1) u i r :=
  { closedUpdates := old.closedUpdates
    replacements := old.replacements
    continuedWork := newCharge
    replacementWork := old.replacementWork
    coordinatorWork := old.coordinatorWork
    balance := physical
    current := old.current
    liveBound := enoughDeletions
    counted := by
      have h := old.counted
      omega
    birthsCount := old.birthsCount
    paid := old.paid
    positive := old.positive
    dense := old.dense
    halved := old.halved
    continuations := virtual
    initializations := old.initializations
    restarts := old.restarts }

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderActiveLifetime.frameWork {x : ExpanderLoopInput} {r : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork : ℕ} {p : ExpanderLoopPhase x}
    (lifetime : ExpanderActiveLifetime r tapes tick firstWork p) :
    (((x.run tapes tick).1.work + 1 : ℕ) : ℝ) - firstWork ≤
      updateBudget x.budget x.m (x.run tapes tick).1.outputs.length x.eps :=
  (lifetime.ledger.bound r.updatePos r.initPos r.restartPos).trans (r.publishedPrefix _)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Reset both origins together at the very first public yield. -/
theorem expanderLoop_initialLifetime {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork : ℕ} {p : ExpanderLoopPhase x}
    (birth : p.birth = x.graph) (outputs : (x.run tapes tick).1.outputs = [])
    (childOutputs : (p.child tapes).outputs = []) (work : firstWork = (x.run tapes tick).1.work + 1)
    (childWork : (p.child tapes).work = p.childTick)
    (budget : ExpanderVirtualBudget p tapes p.childTick) :
    Nonempty (ExpanderActiveLifetime rates tapes tick firstWork p) := by
  subst firstWork
  have accounting : ∃ ledger : ExpanderLoopLedger x.n x.graph.length
      (x.run tapes tick).1.outputs.length ((x.run tapes tick).1.work + 1) ((x.run tapes tick).1.work + 1)
      p.birth.length (p.child tapes).outputs.length rates.update rates.init rates.restart,
      0 ≤ rates.update * (((ledger.closedUpdates.map (· + 1)).sum : ℕ) : ℝ) ∧
      0 ≤ (0 : ℝ) + ledger.replacementWork + ledger.coordinatorWork := by
    rw [birth, outputs, childOutputs]
    refine ⟨ExpanderLoopLedger.initial x.n x.graph.length _ rates.update rates.init rates.restart rates.updatePos,
      ?_, ?_⟩ <;> simp [ExpanderLoopLedger.initial]
  obtain ⟨ledger, retired, afterFirst⟩ := accounting
  refine ⟨⟨p.childTick, (x.run tapes tick).1.work + 1, 0, ?_, childWork, budget,
    ledger, retired, ?_⟩⟩
  · rw [childWork]
    exact ExpanderLifetimeClock.start rates.scale _ _
  · simpa only [sub_self] using afterFirst

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLoop_virtualBudget {x : ExpanderLoopInput} {p : ExpanderLoopPhase x} {tapes : x.Tapes}
    {firstTicks : ℕ} (clean : x.clean tapes)
    (observed : p.sampled = true →
      expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy p.slot tapes =
        (true, initialNatInput x.n p.birth.length p.birth))
    (valid : ValidGraph x.n p.birth) (unit : UnweightedInput p.birth)
    (letFirst : let p0 := {p with childTick := firstTicks}
      (p0.child tapes).done = false ∧ (p0.child tapes).machine.halted = false ∧
        p0.program[(p0.child tapes).machine.pc]? = some .yield ∧ (p0.child tapes).outputs = []) :
    ExpanderVirtualBudget p tapes firstTicks := by
  let f : ExpanderLoopPhase x := {p with childTick := firstTicks}
  obtain ⟨openFirst, liveFirst, yieldFirst, first⟩ := letFirst
  cases mode : p.sampled
  · have work (k : ℕ) :
        let q : ExpanderLoopPhase x := {p with childTick := k}
        (q.child tapes).done = false → (q.child tapes).machine.halted = false →
        q.program[(q.child tapes).machine.pc]? = some .yield →
        (q.child tapes).work + 1 = 11 + 22 * p.birth.length + 27 * (q.child tapes).outputs.length := by
      intro q opened live yielded
      have run := p.exactRun tapes mode k
      change q.child tapes = _ at run
      rw [run] at opened live yielded ⊢
      exact (expanderExactCheckpoint x.n p.birth.length p.birth.length x.eta p.birth
        (p.response tapes) (tapes p.slot) valid unit k opened live
        (by simpa only [ExpanderLoopPhase.program, q, mode, Bool.false_eq_true, if_false, supplyRealParameter] using yielded)).2.2
    have base := work firstTicks openFirst liveFirst yieldFirst
    change (f.child tapes).work + 1 = _ at base
    rw [show (f.child tapes).outputs = [] from first, List.length_nil, Nat.mul_zero, Nat.add_zero] at base
    refine ⟨?_, ?_⟩
    · change (((f.child tapes).work + 1 : ℕ) : ℝ) ≤ _
      rw [base]
      exact le_max_left _ _
    · intro k q q0 opened live yielded
      change (((q.child tapes).work + 1 : ℕ) : ℝ) - (((f.child tapes).work + 1 : ℕ) : ℝ) ≤ _
      have current := work k opened live yielded
      change (q.child tapes).work + 1 = 11 + 22 * p.birth.length + 27 * (q.child tapes).outputs.length at current
      rw [current, base]
      simpa only [Nat.add_zero, Nat.cast_add, add_sub_cancel_left] using
        (le_max_left ((27 * (q.child tapes).outputs.length : ℕ) : ℝ)
          (updateBudget x.childBudget p.birth.length (q.child tapes).outputs.length x.eta))
  · have cert := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
      x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph p.birth
      x.strategy p.slot tapes (observed mode) valid unit (clean p.slot)
    obtain ⟨stop, finished, initial, rest, finalOutputs, init, frames⟩ := cert.1
    let plain := sampledRefreshProgram x.childStrength
    let run i := interaction plain x.n p.birth.length 0 p.birth.length x.eta p.birth true
      (p.response tapes) (tapes p.slot) i
    have snapshot (k : ℕ) :
        let q : ExpanderLoopPhase x := {p with childTick := k}
        (q.child tapes).done = false → (q.child tapes).machine.halted = false →
        q.program[(q.child tapes).machine.pc]? = some .yield →
        (run (k+1)).outputs[(q.child tapes).outputs.length]? =
          some ⟨(q.child tapes).G, readOutput (q.child tapes).machine, (q.child tapes).work+1⟩ := by
      intro q opened live fetched
      let snap : Snapshot := ⟨(q.child tapes).G, readOutput (q.child tapes).machine, (q.child tapes).work+1⟩
      have emitted := onlineStep_yield_outputs q.program x.n q.birth.length 0 q.birth.length x.eta
        q.birth true (q.response tapes) (tapes q.slot) (q.child tapes) opened live fetched
      change (p.childStep tapes (q.child tapes)).outputs = (q.child tapes).outputs ++ [snap] at emitted
      have following := p.sampledRun tapes mode (k+1)
      change ((p.childStep tapes)^[k+1]) p.seed = _ at following
      rw [Function.iterate_succ_apply'] at following
      change p.childStep tapes (q.child tapes) = _ at following
      rw [following] at emitted
      change (run (k+1)).outputs = (q.child tapes).outputs ++ [snap] at emitted
      rw [emitted, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have transfer (k j : ℕ) (o : Snapshot) (found : (run k).outputs[j]? = some o) :
        (run stop).outputs[j]? = some o := by
      rcases le_total k stop with early | late
      · have h := interaction_outputs_prefix plain x.n p.birth.length 0 p.birth.length x.eta p.birth true
          (p.response tapes) (tapes p.slot) early
        have jValid : j < (run k).outputs.length := (List.getElem?_eq_some_iff.mp found).1
        rw [List.prefix_iff_getElem?.mp h j jValid, ← List.getElem?_eq_getElem jValid]
        exact found
      · have eq : run k = run stop :=
          interaction_after_inactive plain x.n p.birth.length 0 p.birth.length x.eta p.birth true
            (p.response tapes) (tapes p.slot) late (Or.inl finished)
        rwa [eq] at found
    have found := snapshot firstTicks openFirst liveFirst yieldFirst
    change (run (firstTicks+1)).outputs[(f.child tapes).outputs.length]? =
      some ⟨(f.child tapes).G, readOutput (f.child tapes).machine, (f.child tapes).work+1⟩ at found
    rw [show (f.child tapes).outputs = [] from first, List.length_nil] at found
    have initialEq : initial.work = (f.child tapes).work + 1 := by
      have head := transfer (firstTicks+1) 0 _ found
      change (run stop).outputs = initial :: rest at finalOutputs
      rw [finalOutputs] at head
      exact congrArg Snapshot.work (Option.some.inj (show some initial = _ from head))
    refine ⟨?_, ?_⟩
    · change (((f.child tapes).work + 1 : ℕ) : ℝ) ≤ _
      rw [← initialEq]
      exact init.trans (le_max_right _ _)
    · intro k q q0 opened live yielded
      have hit := snapshot k opened live yielded
      obtain ⟨_, _, _, paid⟩ := frames (q.child tapes).outputs.length _
        (transfer (k+1) (q.child tapes).outputs.length _ hit)
      rw [initialEq] at paid
      exact paid.trans (le_max_right _ _)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

theorem expanderSeeded_support (P : OnlineProgram) (regs : List (Bool × ℕ))
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs)
    (n m T : ℕ) (eta : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape)
    (seed : InteractionState) (init : RegistersSupported regs seed.machine) (k : ℕ) :
    RegistersSupported regs (((onlineStep P n m 0 T eta G true S tape)^[k]) seed).machine := by
  induction k with
  | zero => exact init
  | succ k ih =>
    let s := ((onlineStep P n m 0 T eta G true S tape)^[k]) seed
    change RegistersSupported regs s.machine at ih
    rw [Function.iterate_succ_apply']
    change RegistersSupported regs (onlineStep P n m 0 T eta G true S tape s).machine
    by_cases stop : s.done = true ∨ s.machine.halted = true
    · simpa [onlineStep, stop] using ih
    have live : s.machine.halted = false := by cases h : s.machine.halted <;> simp_all
    cases fetch : P[s.machine.pc]? with
    | none =>
      simp only [onlineStep, stop, if_false, fetch]
      exact ⟨ih.natural, ih.real⟩
    | some op =>
      have writes := tracked op (List.mem_of_getElem? fetch)
      cases op with
      | core ins =>
        have step := coreSupport (onlineCoreCode P) s.machine ins live (by simp [onlineCoreCode, fetch]) ih writes
        rw [onlineStep_core_fetch P n m 0 T eta G true S tape s ins
          (by cases h : s.done <;> simp_all) live fetch]
        exact step
      | yield =>
        simp only [onlineStep, stop, if_false, fetch]
        split <;> (try split) <;> exact ⟨ih.natural, ih.real⟩
      | _ =>
        constructor
        all_goals
          intro i absent
          simp_all [onlineStep, destination, Function.update_apply, ih.natural, ih.real] <;>
            rintro rfl <;> contradiction

/-- At public yields only the registers of the two existing child
programs and the supplied coefficient can occur in the active view. -/
theorem expanderLoop_supportedView {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick : ℕ} {p : ExpanderLoopPhase x}
    (opened : (p.child tapes).done = false) (running : (p.child tapes).machine.halted = false)
    (yielded : p.program[(p.child tapes).machine.pc]? = some .yield)
    (view : activeChildState (x.run tapes tick).1.machine ((p.child tapes).machine.pc + 1) =
      (p.paused tapes).machine) :
    RegistersSupported expanderRestartRegisters (activeChildState (x.run tapes tick).1.machine 0) := by
  have coefficient : (true, 2000) ∈ expanderRestartRegisters :=
    switchRegisters_strength_mem _ _
  have pSeed : RegistersSupported expanderRestartRegisters p.seed.machine := by
    constructor
    · intro i _
      rfl
    · intro i absent
      have notCoefficient : i ≠ 2000 := fun hi => absent (hi.symm ▸ coefficient)
      simp [ExpanderLoopPhase.seed, supplyRealParameter, Function.update_apply, notCoefficient]
  have pCode : ∀ op ∈ p.program, ∀ r, destination op = some r → r ∈ expanderRestartRegisters := by
    intro op h r eq
    apply switchRegisters_le_withStrength
    simp only [switchRegisters, List.mem_eraseDups, List.mem_filterMap]
    refine ⟨op, ?_, eq⟩
    cases mode : p.sampled
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
        (by simpa only [ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using h))))
    · exact List.mem_append.mpr (.inr
        (by simpa only [ExpanderLoopPhase.program, mode, if_true] using h))
  have supported := expanderSeeded_support p.program expanderRestartRegisters pCode x.n
    p.birth.length p.birth.length x.eta p.birth (p.response tapes) (tapes p.slot) p.seed pSeed p.childTick
  have paused : (p.paused tapes).machine =
      {(p.child tapes).machine with pc := (p.child tapes).machine.pc + 1} := by
    exact expanderPrivateCheckpoint_memory p.program x.n p.birth.length 0 p.birth.length
      x.eta p.birth true (tapes p.slot) (p.child tapes) opened running yielded
  have state := congrArg (fun s : ArithmeticState => {s with pc := 0}) view
  change activeChildState (x.run tapes tick).1.machine 0 = _ at state
  rw [state, paused]
  exact ⟨supported.natural, supported.real⟩

/-- All first-publication layouts have the same protected metadata and
the same local work origin, including when the graph is empty. -/
theorem expanderLoop_firstInvariant {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork : ℕ} {p : ExpanderLoopPhase x}
    (ready : ExpanderLoopReady x tapes tick firstWork p) (data : ExpanderLoopInitialData tapes tick firstWork p)
    (clean : x.clean tapes)
    (unused : ∀ j : Fin (x.slots+1), p.slot.val < j.val → ExpanderUnusedSlot p tapes tick j) :
    ExpanderRunInvariant rates tapes tick firstWork p := by
  have budget : ExpanderVirtualBudget p tapes p.childTick := by
    apply expanderLoop_virtualBudget clean ready.birthObserved ready.birthValid ready.birthUnit
    exact ⟨ready.childOpen, ready.childLive, ready.childYield, data.childOutputs⟩
  have life := expanderLoop_initialLifetime (rates := rates) data.birth data.publishedPrefix data.childOutputs
    data.work data.childWork budget
  refine ⟨?_, life⟩
  obtain ⟨start, seed, fresh, boot, path⟩ := data.entry
  have cell : 3*seed.birth.length < (x.run tapes start).1.machine.nr 57 := by
    rw [boot.location]
    have := fresh.capacity
    omega
  have low : (x.run tapes start).1.machine.nr 57 < (x.run tapes start).1.machine.nr 56 := by
    rw [boot.location, boot.floor]
    omega
  refine ⟨data.sampled, data.birth ▸ List.Sublist.refl _, ?_,
    data.retained.symm ▸ List.Sublist.refl _, ?_,
    (path.control 57 (by decide)).trans boot.location, (path.control 56 (by decide)).trans boot.floor,
    ?_, unused, expanderLoop_supportedView ready.childOpen ready.childLive ready.childYield ready.virtual⟩
  · intro _ _
    rw [path.control 60 (by decide), fresh.liveCount, data.retained, path.birth]
  · rw [data.slot]
    simpa using ready.birthCapacity.trans (Nat.le_max_right 2 x.m)
  · rw [path.control 57 (by decide)]
    exact ((path.memory _ cell low).2).trans boot.coefficient

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Before the first output there have been no public replies. The
boot preserves the initial tapes and clears the unused bank region. -/
theorem expanderLoop_initialUnused {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork : ℕ} {p : ExpanderLoopPhase x}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (initial : ExpanderLoopInitialData tapes tick firstWork p)
    (j : Fin (x.slots+1)) (high : p.slot.val < j.val) :
    ExpanderUnusedSlot p tapes tick j := by
  obtain ⟨start, seed, fresh, boot, path⟩ := initial.entry
  have seedHigh : seed.slot.val < j.val := by rwa [path.slot] at high
  have absent := expanderLoop_slotAbsent (tapes := tapes) (hi := tick) (j := j)
    (by rw [ready.slot]; exact high)
  have count := expanderLoop_otherRead p tapes 0 tick j (Nat.zero_le _) (fun i _ hi draw => absent i hi.le (expanderLoop_afterBootAtDraw x _ draw))
  have publicationCount := expanderLoop_otherPublications p tapes 0 tick j (Nat.zero_le _) (fun i _ hi entry => absent i hi.le (entry ▸ expanderLoop_afterBootAtPublic x))
  have still := expanderLoop_noDrawInterval (x := x) (tapes := tapes) (start := 0) (finish := start)
    (Nat.zero_le _) (by rw [boot.quiet]; rfl)
  have nat :
      contextBankView (x.run tapes start).1.machine.nm ((x.run tapes start).1.machine.nr 56)
        ((x.run tapes start).1.machine.nr 2) j.val = (fun _ => 0) := by
    funext i
    unfold contextBankView
    apply (boot.high _ ?_).1
    unfold contextAddress
    have positive : 0 < 2^(x.run tapes start).1.machine.nr 2 := by positivity
    exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ positive).trans (Nat.le_add_right _ _))
  have real :
      contextBankView (x.run tapes start).1.machine.rm ((x.run tapes start).1.machine.nr 56)
        ((x.run tapes start).1.machine.nr 2) j.val = (fun _ => 0) := by
    funext i
    unfold contextBankView
    apply (boot.high _ ?_).2
    unfold contextAddress
    have positive : 0 < 2^(x.run tapes start).1.machine.nr 2 := by positivity
    exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ positive).trans (Nat.le_add_right _ _))
  obtain ⟨hN, hR⟩ := path.banks j seedHigh nat real
  have other : j ≠ seed.slot := fun equal => (Nat.ne_of_lt seedHigh) (congrArg Fin.val equal).symm
  exact ⟨fun i hi entry => absent i hi.le (entry ▸ le_rfl), publicationCount.trans rfl, count.trans rfl,
    (path.otherTape j other).trans (congrFun still j), hN, hR⟩

theorem expanderLoop_activatedRegister {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores) :
    (x.run tapes q.callbackTick).1.machine.nr 1 = q.slot.val :=
  (a.runFrame.control 1 (by decide)).trans
    ((a.registers 1 (by decide)).trans (ready.slot.trans (congrArg Fin.val a.slot).symm))

/-- The public receive only writes its two natural message words.
Their endpoint is strictly before the protected context floor. -/
theorem expanderLoop_receiveHigh {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores) :
    ∀ i ≥ (x.run tapes tick).1.machine.nr 56,
      (x.run tapes mounted).1.machine.nm i = (x.run tapes tick).1.machine.nm i :=
  a.high

/-- A public deletion has a sublist live graph. This carries the
phase's ancestry even when edges have the same pair of endpoints. -/
theorem expanderLoop_deletionSublist {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id : ℕ} (d : ExpanderLoopDeletion x tapes tick firstWork id) :
    (x.run tapes (tick+1)).1.G.Sublist (x.run tapes tick).1.G := by
  classical
  have accepted := d.accepted
  by_cases found : ∃ e ∈ (x.run tapes tick).1.G, e.id = id
  · have same : (x.run tapes tick).1.G.filter (fun e => e.id ≠ id) = (x.run tapes (tick+1)).1.G := by
      simpa [deliver, found] using accepted
    rw [← same]
    exact List.filter_sublist
  · simp [deliver, found] at accepted

theorem expanderLoop_keptControl {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p) (state : ExpanderLoopMachineCheckpoint tapes tick p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick+dispatchTicks)).1 dispatchTicks (q.retires (x.run tapes q.callbackTick).1))
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick+dispatchTicks) finish q)
    (clean : x.clean tapes) :
    (x.run tapes (tick+1)).1.G.Sublist (x.run tapes tick).1.G ∧ ExpanderLoopMachineCheckpoint tapes finish q := by
  have sublist := expanderLoop_deletionSublist deletion
  have s0 := expanderLoop_activatedRegister ready a
  have s1 : (x.run tapes finish).1.machine.nr 1 = q.slot.val :=
    (replay.fields 1 (by decide)).trans ((d.registers 1 (by decide) (by decide) (by decide)).trans s0)
  have draws := congrArg (fun z : InteractionState => z.history.2.2.length) d.state
  have tape := expanderLoop_noDrawInterval (x := x) (tapes := tapes)
    (Nat.le_add_right q.callbackTick dispatchTicks) draws
  have other (j : Fin (x.slots+1)) (high : q.slot.val < j.val) : ExpanderUnusedSlot q tapes finish j := by
    have oldHigh : p.slot.val < j.val := by simpa only [a.slot] using high
    let old := state.unused j oldHigh
    have low (i : ℕ) : ((x.run tapes tick).1.machine.nr 56) ≤
        contextAddress ((x.run tapes tick).1.machine.nr 2) j.val ((x.run tapes tick).1.machine.nr 56+i) := by
      unfold contextAddress
      have pos : 0 < 2^(x.run tapes tick).1.machine.nr 2 := by positivity
      exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _))
    have inN :
        contextBankView (x.run tapes mounted).1.machine.nm ((x.run tapes mounted).1.machine.nr 56)
          ((x.run tapes mounted).1.machine.nr 2) j.val = (fun _ => 0) := by
      rw [a.registers 56 (by decide), a.registers 2 (by decide)]
      funext i
      unfold contextBankView
      rw [expanderLoop_receiveHigh ready deletion a _ (low i)]
      exact congrFun old.nat i
    have inR :
        contextBankView (x.run tapes mounted).1.machine.rm ((x.run tapes mounted).1.machine.nr 56)
          ((x.run tapes mounted).1.machine.nr 2) j.val = (fun _ => 0) := by
      rw [a.registers 56 (by decide), a.registers 2 (by decide), a.realPrefix]
      exact old.real
    have absent := expanderLoop_slotAbsent (tapes := tapes) (hi := finish) (j := j) (by rw [s1]; exact high)
    exact expanderLoop_continueUnused ready old high deletion a d tape replay inN inR (fun i _ hi entry => absent i hi.le (entry ▸ le_rfl))
  exact ⟨sublist, expanderLoop_nextControl ready state deletion a d replay clean sublist other
    (expanderLoop_supportedView a.childDone a.childLive a.childYield replay.virtual)⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLoop_continuedLifetime {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (lifetime : ExpanderActiveLifetime rates tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q)
    (samePhase : ∀ t, ({q with childTick := t}.child tapes) = ({p with childTick := t}.child tapes))
    (childCost : (q.child tapes).work = (p.child tapes).work + (q.childTick - p.childTick))
    (elapsed : (x.run tapes finish).1.work - (x.run tapes tick).1.work ≤ rates.scale * (q.childTick - p.childTick))
    (workMono : (x.run tapes tick).1.work ≤ (x.run tapes finish).1.work) :
    Nonempty (ExpanderActiveLifetime rates tapes finish firstWork q) := by
  let age := (q.child tapes).outputs.length
  let delta := q.childTick - p.childTick
  let physical := (x.run tapes finish).1.work - (x.run tapes tick).1.work
  have elapsed' : physical ≤ rates.scale * delta := elapsed
  have clock := lifetime.clock.advance elapsed'
  rw [show (p.child tapes).work + 1 + delta = (q.child tapes).work + 1 by omega,
    show (x.run tapes tick).1.work + 1 + physical = (x.run tapes finish).1.work + 1 by
      dsimp only [physical]; omega] at clock
  have budget : ExpanderVirtualBudget q tapes lifetime.virtualStart := by
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [samePhase lifetime.virtualStart, a.birth]
      exact lifetime.budget.initial
    · intro k
      dsimp only
      have program : ({q with childTick := k}).program = ({p with childTick := k}).program := by
        simp only [ExpanderLoopPhase.program, a.mode]
      rw [program, samePhase k, samePhase lifetime.virtualStart, a.birth]
      exact lifetime.budget.continued k
  have zero : ({q with childTick := lifetime.virtualStart}.child tapes).work = lifetime.virtualStart :=
    (congrArg InteractionState.work (samePhase lifetime.virtualStart)).trans lifetime.clockZero
  have virtual := budget.continued q.childTick a.childDone a.childLive a.childYield
  change _ - ((({q with childTick := lifetime.virtualStart}.child tapes).work + 1 : ℕ) : ℝ) ≤ _ at virtual
  rw [zero] at virtual
  have physicalCost : (((x.run tapes finish).1.work + 1 : ℕ) : ℝ) - lifetime.physicalStart ≤
      rates.update * ((age : ℝ)+1) := by
    have castBound : (((x.run tapes finish).1.work + 1 : ℕ) : ℝ) - lifetime.physicalStart ≤
        (rates.scale : ℝ) * ((((q.child tapes).work + 1 : ℕ) : ℝ) - (lifetime.virtualStart + 1 : ℕ)) := by
      have casted := (Nat.cast_le (α := ℝ)).mpr clock.charge
      simpa only [Nat.cast_mul, Nat.cast_sub clock.publicOrder, Nat.cast_sub clock.virtualOrder] using casted
    exact (castBound.trans (mul_le_mul_of_nonneg_left virtual (by positivity))).trans
      (rates.childUpdate q.birth.length (a.birth.symm ▸ ready.birthCapacity) age)
  have history : (x.run tapes finish).1.outputs.length = (x.run tapes tick).1.outputs.length + 1 := by
    rw [replay.outputs, deletion.output, List.length_append, List.length_singleton]
  have cap : x.graph.length - p.birth.length ≤ (x.run tapes tick).1.outputs.length + 1 :=
    lifetime.ledger.liveBound.trans (Nat.le_succ _)
  have amount : (((x.run tapes finish).1.work + 1 : ℕ) : ℝ) - firstWork ≤
      (lifetime.closedWork + rates.update * ((age : ℝ)+1)) +
        lifetime.ledger.replacementWork + lifetime.ledger.coordinatorWork := by
    linarith [lifetime.afterFirst]
  have estimate : lifetime.closedWork + rates.update * ((age : ℝ)+1) ≤
      rates.update * (((lifetime.ledger.closedUpdates.map (· + 1)).sum : ℕ) +
        ((p.child tapes).outputs.length + 1 : ℕ) + 1) := by
    dsimp only [age]
    rw [a.childOutput, Nat.cast_add, Nat.cast_one]
    linarith [lifetime.retired]
  have accounting : ∃ ledger : ExpanderLoopLedger x.n x.graph.length
      (x.run tapes finish).1.outputs.length firstWork ((x.run tapes finish).1.work + 1)
      q.birth.length (q.child tapes).outputs.length rates.update rates.init rates.restart,
      lifetime.closedWork ≤ rates.update * (((ledger.closedUpdates.map (· + 1)).sum : ℕ) : ℝ) ∧
      (lifetime.physicalStart : ℝ) - firstWork ≤
        lifetime.closedWork + ledger.replacementWork + ledger.coordinatorWork := by
    rw [history, a.childOutput, a.birth]
    exact ⟨lifetime.ledger.continue cap amount estimate, lifetime.retired, lifetime.afterFirst⟩
  obtain ⟨ledger, retired, afterFirst⟩ := accounting
  exact ⟨⟨lifetime.virtualStart, lifetime.physicalStart, lifetime.closedWork, clock, zero, budget,
    ledger, retired, afterFirst⟩⟩

/-- The kept branch uses the graph side of the deletion, the certificate
for that child snapshot, and the accumulated resource bound. -/
theorem expanderLoop_keepChecked {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (prior : ExpanderRunInvariant rates tapes tick firstWork p)
    (d : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (decision : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1))
    (keep : ¬q.retires (x.run tapes q.callbackTick).1)
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q)
    (clean : x.clean tapes) (eta : 0 < x.eta)
    (sublist : (x.run tapes (tick+1)).1.G.Sublist (x.run tapes tick).1.G)
    (state : ExpanderLoopMachineCheckpoint tapes finish q)
    (lifetime : Nonempty (ExpanderActiveLifetime rates tapes finish firstWork q)) :
    ExpanderContinuedObservations x tapes finish firstWork q ∧ ExpanderRunInvariant rates tapes finish firstWork q := by
  have sampledDense (h : q.sampled = true) : x.n < q.birth.length := by
    rwa [state.selected, decide_eq_true_eq] at h
  have quality := expanderLoop_retainedQuality ready d a clean eta sampledDense keep
  have privateFacts := expanderLoop_continuedPrivateFacts ready clean d a
  have support := privateFacts.support
  have sub : (q.child tapes).G.Sublist q.birth := by
    simpa only [a.childGraph, replay.graph] using state.retained
  have size : ((readOutput (q.child tapes).machine).length : ℝ) ≤ sizeBudget x.budget x.n x.m x.eps := by
    apply privateFacts.size.trans
    cases mode : q.sampled
    · simp only [Bool.false_eq_true, if_false]
      have sparse : q.birth.length ≤ x.n := Nat.le_of_not_gt (by simpa [mode] using state.selected)
      exact (by exact_mod_cast sub.length_le.trans sparse : ((q.child tapes).G.length : ℝ) ≤ x.n).trans rates.exactSize
    · simp only [if_pos (rfl : true = true)]
      exact rates.sampledSize _ (a.birth.symm ▸ ready.birthCapacity)
  obtain ⟨work⟩ := lifetime
  exact ⟨expanderLoop_continueObservations ready d a decision replay sub quality support size work.frameWork,
    state, ⟨work⟩⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxRecDepth 8192

set_option maxHeartbeats 650000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

attribute [local irreducible] expanderCoordinatorTargets

theorem expanderLoop_chargeAtPublication
    {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)}
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1))
    (output : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q)
    (yieldWork : (x.run tapes (tick+1)).1.work = (x.run tapes tick).1.work + 1)
    (dispatchTime : dispatchTicks ≤ 10)
    (replayTime : finish - (q.callbackTick + dispatchTicks) ≤ (4 * x.bits + 16) +
      (1 + stores.length * (26 + (x.bits + 2) * (11 + 4 * (x.bits + 2)) + 4 * x.bits))) :
    (x.run tapes finish).1.work - (x.run tapes tick).1.work ≤
      (103 + (2 * (expanderCoordinatorTargets x.D x.q x.strength).length + 3)) *
        (x.bits + 2) ^ 2 * (q.childTick - p.childTick) := by
  let localTicks := q.childTick - (p.childTick + 1)
  let router := 2 * (expanderCoordinatorTargets x.D x.q x.strength).length + 3
  let front := 1 + ((8 * x.bits + 25) + 8) + router
  let compute := localTicks * (4 * x.bits + 18) + 2
  let replay := finish - (q.callbackTick + dispatchTicks)
  have dispatchWork := congrArg InteractionState.work d.state
  have afterPrivate := a.work
  have afterReplay := output.work
  have bound := expanderLoop_continuationCharge x.bits localTicks stores.length front compute dispatchTicks
    replay router a.storeCount le_rfl le_rfl dispatchTime replayTime
  change (x.run tapes (q.callbackTick+dispatchTicks)).1.work =
    (x.run tapes q.callbackTick).1.work + dispatchTicks at dispatchWork
  have ticks := a.childProgress
  have equality : q.childTick - p.childTick = localTicks + 1 := by dsimp [localTicks]; omega
  have time : q.callbackTick - (tick+1) ≤ front+compute := by
    have h := a.cost
    change q.callbackTick-(tick+1) ≤ front+compute at h
    exact h
  have coeff : 100 + (router + 3) = 103 + router := by omega
  rw [coeff] at bound
  change (x.run tapes finish).1.work - (x.run tapes tick).1.work ≤
    (103+router)*(x.bits+2)^2*(q.childTick-p.childTick)
  rw [equality, afterReplay, dispatchWork, afterPrivate, yieldWork]
  change ((x.run tapes tick).1.work + 1 + (q.callbackTick - (tick + 1)) + dispatchTicks + replay) -
    (x.run tapes tick).1.work ≤ _
  exact (show _ ≤ front+compute+dispatchTicks+replay+1 by omega).trans bound

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxHeartbeats 1400000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem onlineStep_live_work (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).machine.halted = false) :
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).work = s.work+ticks := by
  let f := onlineStep P n m b T ε G dec S ω
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let q := f^[k] s
    rw [Function.iterate_succ_apply'] at running live ⊢
    change (f q).done = false at running
    change (f q).machine.halted = false at live
    have active : ¬ (q.done = true ∨ q.machine.halted = true) := by
      intro stopped
      have stop : f q = q := by simp [f,onlineStep,stopped]
      rw [stop] at running live
      simp [running,live] at stopped
    have runningQ : q.done = false := by cases h : q.done <;> simp_all
    have liveQ : q.machine.halted = false := by cases h : q.machine.halted <;> simp_all
    have increment : (f q).work = q.work+1 := by
      simp only [f,onlineStep,if_neg active]
      cases fetch : P[q.machine.pc]? with
      | none => rfl
      | some op =>
        cases op <;> try rfl
        repeat' first | rfl | split
    change (f q).work = _
    rw [increment,show q.work = s.work+k from ih runningQ liveQ]
    omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Before a child reaches a live yield its work is the elapsed number
of virtual instructions. Finished or halted states are absorbing. -/
theorem expanderLoop_childWork {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (k : ℕ)
    (active : ((p.childStep tapes)^[k] p.seed).done = false)
    (live : ((p.childStep tapes)^[k] p.seed).machine.halted = false) :
    ((p.childStep tapes)^[k] p.seed).work = k := by
  simpa only [ExpanderLoopPhase.childStep, ExpanderLoopPhase.seed, supplyRealParameter, Nat.zero_add] using
    onlineStep_live_work p.program x.n p.birth.length 0 p.birth.length x.eta
      p.birth true (p.response tapes) (tapes p.slot) p.seed k active live

theorem expanderLoop_privateDelta {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (activated : ExpanderLoopActivation x tapes tick id p q mounted stores) :
    (q.child tapes).work = (p.child tapes).work + (q.childTick - p.childTick) := by
  have before := expanderLoop_childWork p tapes p.childTick ready.childOpen ready.childLive
  have after := expanderLoop_childWork q tapes q.childTick activated.childDone activated.childLive
  change (p.child tapes).work = p.childTick at before
  change (q.child tapes).work = q.childTick at after
  rw [before, after]
  have := activated.childProgress
  omega

theorem expanderLoop_sameVirtualBirth {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores) (k : ℕ) :
    ({q with childTick := k}.child tapes) = ({p with childTick := k}.child tapes) := by
  unfold ExpanderLoopPhase.child ExpanderLoopPhase.childStep ExpanderLoopPhase.seed
  unfold ExpanderLoopPhase.response ExpanderLoopPhase.program
  rw [a.birth, a.slot, a.mode]

theorem expanderLoop_continueTime {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork id mounted dispatchTicks finish : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (decision : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1))
    (replay : ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q)
    (dispatch : dispatchTicks ≤ 10)
    (reread : finish - (q.callbackTick + dispatchTicks) ≤ (4 * x.bits + 16) +
      (1 + stores.length * (26 + (x.bits + 2) * (11 + 4 * (x.bits + 2)) + 4 * x.bits))) :
    (x.run tapes finish).1.work ≤ (x.run tapes tick).1.work + rates.scale * (q.childTick - p.childTick) ∧
    (x.run tapes tick).1.work ≤ (x.run tapes finish).1.work := by
  have yieldWork := x.acceptedYieldWork tapes tick ready.pc ready.openState ready.live
  have work := expanderLoop_chargeAtPublication (firstWork := firstWork) a decision replay yieldWork dispatch reread
  have bound := work.trans (Nat.mul_le_mul_right _ rates.childScale)
  have afterDispatch := congrArg InteractionState.work decision.state
  change (x.run tapes (q.callbackTick + dispatchTicks)).1.work =
    (x.run tapes q.callbackTick).1.work + dispatchTicks at afterDispatch
  have mono : (x.run tapes tick).1.work ≤ (x.run tapes finish).1.work := by
    rw [replay.work, afterDispatch, a.work, yieldWork]
    omega
  exact ⟨by omega, mono⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- This is the checkpoint assertion that the single machine run
maintains. Its mathematical part is reused by both dispatch branches. -/
theorem expanderLoop_assemble {x : ExpanderLoopInput} {tapes : x.Tapes}
    (rates : ExpanderLoopRates x) (clean : x.clean tapes) (eta : 0 < x.eta)
    (startup : ∃ tick firstWork p,
      ExpanderLoopReady x tapes tick firstWork p ∧ ExpanderRunInvariant rates tapes tick firstWork p)
    (keptControl : ∀ {tick firstWork id mounted dispatchTicks finish p q stores},
      ExpanderLoopReady x tapes tick firstWork p → ExpanderLoopMachineCheckpoint tapes tick p →
      ExpanderLoopDeletion x tapes tick firstWork id →
      ExpanderLoopActivation x tapes tick id p q mounted stores →
      ExpanderLoopDecision x (x.run tapes q.callbackTick).1
        (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks (q.retires (x.run tapes q.callbackTick).1) →
      ¬q.retires (x.run tapes q.callbackTick).1 →
      ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q →
      (x.run tapes (tick+1)).1.G.Sublist (x.run tapes tick).1.G ∧ ExpanderLoopMachineCheckpoint tapes finish q)
    (restart : ∀ {tick firstWork id mounted dispatchTicks p q stores},
      ExpanderLoopReady x tapes tick firstWork p → ExpanderRunInvariant rates tapes tick firstWork p →
      ExpanderLoopDeletion x tapes tick firstWork id →
      ExpanderLoopActivation x tapes tick id p q mounted stores →
      ExpanderLoopDecision x (x.run tapes q.callbackTick).1
        (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks (q.retires (x.run tapes q.callbackTick).1) →
      (x.run tapes (q.callbackTick + dispatchTicks)).2 = (x.run tapes q.callbackTick).2 →
      dispatchTicks ≤ 10 →
      q.retires (x.run tapes q.callbackTick).1 →
      ∃ finish next, q.callbackTick + dispatchTicks ≤ finish ∧
        (x.run tapes finish).1.G = (x.run tapes (tick+1)).1.G ∧
        ExpanderLoopReady x tapes finish firstWork next ∧ ExpanderRunInvariant rates tapes finish firstWork next) :
    ExpanderLoopObligations x tapes (ExpanderRunInvariant rates tapes) := by
  refine ⟨startup, ?_, ?_, restart⟩
  · intro tick firstWork id p q mounted stores ready prior _ activation sampled saved
    exact expanderLoop_liveCounter ready prior.state activation eta sampled saved
  · intro tick firstWork id p q mounted stores dispatchTicks finish ready prior deletion a decision keep replay
      dispatch replayTime
    obtain ⟨sublist, state⟩ := keptControl ready prior.state deletion a decision keep replay
    obtain ⟨elapsed, monotone⟩ := expanderLoop_continueTime (rates := rates) ready a decision replay dispatch replayTime
    obtain ⟨lifetime⟩ := prior.resources
    have next := expanderLoop_continuedLifetime ready lifetime deletion a replay (expanderLoop_sameVirtualBirth a)
      (expanderLoop_privateDelta ready a) (by omega) monotone
    exact expanderLoop_keepChecked ready prior deletion a decision keep replay clean eta sublist state next

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

namespace AdaptiveRefresh.Main.Reduction

noncomputable def expanderLoopInputFor (D q strength n m T : ℕ) (c K R eps : ℝ)
    (G : Graph) (S : Strategy) (B : ResourceBounds) : ExpanderLoopInput :=
  { D := D
    q := q
    strength := strength
    n := n
    m := m
    T := T
    eps := eps
    phi := (K * logCapacity m ^ 4)⁻¹
    rho := R * logCapacity m ^ q
    eta := phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps
    confidence := (c + 1) + 2
    graph := G
    strategy := S
    budget := B }

/-- Assemble the deterministic execution argument without changing the
probability law or the existing published execution statement. -/
theorem expanderCoordinatorPathwise_of_loop
    (checkpoints :
      ∀ (h D q strength : ℕ) (c K R : ℝ),
        0 < c → 1 ≤ K → 1 ≤ R → 4 * K ^ 2 * R ^ 2 ≤ (D : ℝ) → 1 ≤ strength →
        ∃ B : ResourceBounds, PositiveBounds B ∧
          ∀ (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy),
            let x := expanderLoopInputFor D q strength n m T c K R eps G S B
            0 < eps → eps < 1 / 2 → ValidGraph n G → G.length ≤ m →
            ExpanderInputs n x.phi x.rho G → T ≤ (n + m + 2) ^ h → Measurable S →
            ∀ tapes : x.Tapes, x.clean tapes → ∃ invariant, ExpanderLoopObligations x tapes invariant) :
    ExpanderCoordinatorPathwise := by
  intro h D q strength c K R hc hK hR hD hStrength
  obtain ⟨B, positive, check⟩ := checkpoints h D q strength c K R hc hK hR hD hStrength
  refine ⟨B, positive, ?_⟩
  intro n m T eps G S
  dsimp only
  intro hEps hSmall hValid hCap hInput hT hS tapes clean
  let x := expanderLoopInputFor D q strength n m T c K R eps G S B
  have good : x.clean tapes := clean
  obtain ⟨invariant, facts⟩ :=
    check n m T eps G S hEps hSmall hValid hCap hInput hT hS tapes good
  exact expanderLoop_terminal (x := x) tapes (invariant := invariant) facts good

/-- The coordinator with the fixed boot, continuation, and replacement
passages realizes its required pathwise execution on every clean tape. -/
theorem expanderCoordinatorPathwise_checkedLoop : ExpanderCoordinatorPathwise := by
  apply expanderCoordinatorPathwise_of_loop
  intro h D q strength c K R hC hK hR hD hStrength
  let confidence := (c+1)+2
  have Dpos : 0 < D := by
    have : (0 : ℝ) < (D : ℝ) :=
      (show 0 < 4*K^2*R^2 by have := zero_lt_one.trans_le hK; have := zero_lt_one.trans_le hR; positivity).trans_le hD
    exact_mod_cast this
  obtain ⟨B, positive, uniform⟩ := expanderLoop_chooseBudget D q strength confidence Dpos
  refine ⟨B, positive, ?_⟩
  intro n m T eps G S
  let x := expanderLoopInputFor D q strength n m T c K R eps G S B
  change 0 < eps → eps < 1/2 → ValidGraph n G → G.length ≤ m →
    ExpanderInputs n x.phi x.rho G → T ≤ (n+m+2)^h → Measurable S →
    ∀ tapes : x.Tapes, x.clean tapes → ∃ invariant, ExpanderLoopObligations x tapes invariant
  intro ep small valid cap inputs hT hS tapes clean
  have accuracy : x.eta = phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps := rfl
  have eta : 0 < x.eta := by
    rw [accuracy]
    unfold phaseAccuracy
    positivity
  obtain ⟨rates, init⟩ := uniform x rfl rfl rfl rfl rfl ep small cap accuracy
  have initCover :
      let boot := 10 + (64 + 8 * x.bits + 26 * x.graph.length +
        (16 + ((expanderAccuracyForBootCode x.D x.q).length + (5 * x.bits + 10)))) + 11
      (boot : ℝ) + (103 * ((x.bits : ℝ) + 2) ^ 2) *
        (max ((11 + 22 * x.graph.length : ℕ) : ℝ) (initBudget x.childBudget x.n x.graph.length x.eta) +
          max 0 (updateBudget x.childBudget x.graph.length 0 x.eta)) ≤
      initBudget x.budget x.n x.m x.eps := by
    exact (add_le_add_right (rates.childInit x.graph.length cap) _).trans init
  have startup : ∃ tick firstWork p,
      ExpanderLoopReady x tapes tick firstWork p ∧ ExpanderRunInvariant rates tapes tick firstWork p := by
    have updateZero := rates.updatePos
    have initZero := rates.initPos
    have restartZero := rates.restartPos
    have initialUpdate : 0 ≤ updateBudget x.budget x.m 0 x.eps := by
      have nonnegative : 0 ≤ (2 * rates.update + 4 * rates.init + rates.restart) * ((↑(0 : ℕ) : ℝ) + 1) := by
        positivity
      exact nonnegative.trans (rates.publishedPrefix 0)
    obtain ⟨tick, firstWork, p, ready, first⟩ :=
      expanderLoop_initialReady accuracy valid inputs cap clean (rates.sampledSize x.graph.length cap)
        rates.exactSize initCover initialUpdate
    exact ⟨tick, firstWork, p, ready, expanderLoop_firstInvariant ready first clean (expanderLoop_initialUnused ready first)⟩
  refine ⟨ExpanderRunInvariant rates tapes, expanderLoop_assemble rates clean eta startup ?_ ?_⟩
  · intro tick firstWork id mounted dispatchTicks finish p q stores ready state deletion active dispatch keep replay
    exact expanderLoop_keptControl ready state deletion active dispatch replay clean
  · intro tick firstWork id mounted dispatchTicks p q stores ready prior deletion active decision
      tapesEq window retired
    exact expanderLoop_restartChecked clean eta ready prior deletion active decision tapesEq window retired

end AdaptiveRefresh.Main.Reduction

theorem solution : type_of% @AdaptiveRefresh.Main.Reduction.expanderCoordinatorPathwise_checkedLoop :=
  @AdaptiveRefresh.Main.Reduction.expanderCoordinatorPathwise_checkedLoop
