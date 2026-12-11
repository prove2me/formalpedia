-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_replay_observables
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:30:48.807924+00:00
-- url     : https://prove2.me/submissions/30491ddf-2af6-459f-a4b5-f7da7dfbe665

import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay

open MeasureTheory
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation.Observability

private def arithmeticFields (s : ArithmeticState) :=
  (s.pc, s.nr, s.rr, s.nm, s.rm, s.halted)

instance arithmeticStateMeasurableSpace : MeasurableSpace ArithmeticState :=
  MeasurableSpace.comap arithmeticFields inferInstance

private theorem measurable_fields : Measurable arithmeticFields := Measurable.of_comap_le le_rfl

@[fun_prop] theorem measurable_arithmetic_pc : Measurable ArithmeticState.pc := measurable_fields.fst
@[fun_prop] theorem measurable_arithmetic_nr : Measurable ArithmeticState.nr := measurable_fields.snd.fst
@[fun_prop] theorem measurable_arithmetic_rr : Measurable ArithmeticState.rr := measurable_fields.snd.snd.fst
@[fun_prop] theorem measurable_arithmetic_nm : Measurable ArithmeticState.nm := measurable_fields.snd.snd.snd.fst
@[fun_prop] theorem measurable_arithmetic_rm : Measurable ArithmeticState.rm := measurable_fields.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_arithmetic_halted : Measurable ArithmeticState.halted := measurable_fields.snd.snd.snd.snd.snd

@[fun_prop] theorem measurable_arithmetic_mk {α} [MeasurableSpace α]
    {pc : α → ℕ} {nr nm : α → ℕ → ℕ} {rr rm : α → ℕ → ℝ} {halted : α → Bool}
    (hp : Measurable pc) (hn : Measurable nr) (hr : Measurable rr)
    (hm : Measurable nm) (hw : Measurable rm) (hh : Measurable halted) :
    Measurable (fun x => ArithmeticState.mk (pc x) (nr x) (rr x) (nm x) (rm x) (halted x)) :=
  measurable_comap_iff.mpr (hp.prodMk (hn.prodMk (hr.prodMk (hm.prodMk (hw.prodMk hh)))))

theorem measurable_nat_select {α β} [MeasurableSpace α] [MeasurableSpace β]
    {key : α → ℕ} {f : ℕ → α → β} (hkey : Measurable key) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (key x) x) :=
  (measurable_from_prod_countable_left (f := fun p : α × ℕ => f p.2 p.1) hf).comp
    (measurable_id.prodMk hkey)

theorem measurable_register_read {α β} [MeasurableSpace α] [MeasurableSpace β]
    {regs : α → ℕ → β} {addr : α → ℕ} (hr : Measurable regs) (ha : Measurable addr) :
    Measurable (fun x => regs x (addr x)) :=
  measurable_nat_select ha (fun i => (measurable_pi_apply i).comp hr)

@[fun_prop] theorem measurable_register_write {α β} [MeasurableSpace α] [MeasurableSpace β]
    {regs : α → ℕ → β} {addr : α → ℕ} {v : α → β}
    (hr : Measurable regs) (ha : Measurable addr) (hv : Measurable v) :
    Measurable (fun x => Function.update (regs x) (addr x) (v x)) :=
  measurable_nat_select (f := fun i x => Function.update (regs x) i (v x)) ha
    (fun i => (measurable_update' (a := i)).comp (hr.prodMk hv))

/-- Measurability of one arithmetic instruction also covers indirect loads,
indirect stores and branches on a real comparison. -/
theorem measurable_arithmeticStep (p : List ArithmeticInstruction) : Measurable (arithmeticStep p) := by
  have h (i : ℕ) : Measurable (fun s : ArithmeticState => arithmeticStep p {s with pc := i}) := by
    unfold arithmeticStep
    dsimp only
    cases hget : p[i]? with
    | none =>
      dsimp only
      apply Measurable.ite (measurableSet_eq_fun measurable_arithmetic_halted measurable_const) <;> apply measurable_arithmetic_mk <;> fun_prop
    | some op =>
      cases op <;> dsimp only
      all_goals
        apply Measurable.ite (measurableSet_eq_fun measurable_arithmetic_halted measurable_const)
        · apply measurable_arithmetic_mk <;> fun_prop
        · apply measurable_arithmetic_mk <;>
            first | fun_prop | (apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) <;> exact measurable_const) | apply measurable_register_write <;> first | fun_prop | apply measurable_register_read <;> fun_prop
  have hh := measurable_nat_select measurable_arithmetic_pc h
  exact hh

end AdaptiveRefresh.Main.RAMImplementation.Observability

open MeasureTheory Filter
open scoped Topology
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation.Observability

local instance : BorelSpace (List ℝ) := ⟨rfl⟩
local instance : BorelSpace (List ℕ) := ⟨rfl⟩

theorem continuous_realList_ofFn (n : ℕ) :
    Continuous (fun f : Fin n → ℝ => List.ofFn f) := by
  induction n with
  | zero => simpa [List.ofFn_zero] using (continuous_const : Continuous (fun _ : Fin 0 → ℝ => ([] : List ℝ)))
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact List.continuous_cons.comp
      ((continuous_apply (0 : Fin (n + 1))).prodMk
        (ih.comp (continuous_pi fun j => continuous_apply j.succ)))

theorem continuous_realList_getD (j : ℕ) : Continuous (fun l : List ℝ => l.getD j 0) := by
  induction j with
  | zero =>
    apply continuous_iff_continuousAt.mpr
    intro l
    cases l with
    | nil => rw [ContinuousAt,nhds_nil]; exact tendsto_pure_nhds _ _
    | cons a l => exact List.tendsto_cons_iff.mpr tendsto_fst
  | succ j ih =>
    apply continuous_iff_continuousAt.mpr
    intro l
    cases l with
    | nil => rw [ContinuousAt,nhds_nil]; exact tendsto_pure_nhds _ _
    | cons a l => exact List.tendsto_cons_iff.mpr (ih.continuousAt.tendsto.comp tendsto_snd)

@[fun_prop] theorem measurable_realList_getD {α} [MeasurableSpace α] {l : α → List ℝ} {i : α → ℕ}
    (hl : Measurable l) (hi : Measurable i) : Measurable (fun x => (l x).getD (i x) 0) :=
  measurable_nat_select hi (fun j => (continuous_realList_getD j).measurable.comp hl)

theorem measurable_realList_of_length {α} [MeasurableSpace α] {l : α → List ℝ}
    (hlen : Measurable (fun x => (l x).length))
    (hentry : ∀ i, Measurable (fun x => (l x).getD i 0)) : Measurable l := by
  let run (n : ℕ) (x : α) := List.ofFn (fun i : Fin n => (l x).getD i 0)
  have hr (n : ℕ) : Measurable (run n) :=
    (continuous_realList_ofFn n).measurable.comp (measurable_pi_lambda _ (fun i => hentry i.val))
  have he (x : α) : run (l x).length x = l x := by
    apply List.ext_getElem (by simp [run])
    intro i h1 h2
    simp [run,List.getD_eq_getElem?_getD,h2]
  simpa only [he] using measurable_nat_select hlen hr

@[fun_prop] theorem measurable_realList_length : Measurable (List.length : List ℝ → ℕ) :=
  (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable

@[fun_prop] theorem measurable_realList_append {α} [MeasurableSpace α] {l r : α → List ℝ}
    (hl : Measurable l) (hr : Measurable r) : Measurable (fun x => l x ++ r x) := by
  apply measurable_realList_of_length
  · simp only [List.length_append]; fun_prop
  · intro i
    have h : ∀ x, (l x ++ r x).getD i 0 = if i < (l x).length then (l x).getD i 0
        else (r x).getD (i-(l x).length) 0 := by
      intro x
      split
      · next h => simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
      · next h => simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (le_of_not_gt h)]
    simp only [h]
    apply Measurable.ite (measurableSet_lt measurable_const (measurable_realList_length.comp hl)) <;> fun_prop

end AdaptiveRefresh.Main.RAMImplementation.Observability

open MeasureTheory
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation.Observability

local instance : BorelSpace (List ℕ) := ⟨rfl⟩
local instance : BorelSpace (List ℝ) := ⟨rfl⟩

/-- These are exactly the state fields inspected by future instructions or query packets
in the decremental game. Delivered deletions inspect only the current edge IDs. -/
structure RAMObservable {α} [MeasurableSpace α] (s : α → InteractionState) : Prop where
  machine : Measurable fun x => (s x).machine
  ids : Measurable fun x => (s x).G.map Edge.id
  message : Measurable fun x => (s x).message
  history : Measurable fun x => (s x).history
  outputs : Measurable fun x => (s x).outputs.length
  work : Measurable fun x => (s x).work
  done_ : Measurable fun x => (s x).done

variable {α : Type*} [MeasurableSpace α]

private lemma observable_ite {t f : α → InteractionState} {p : α → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (ht : RAMObservable t) (hf : RAMObservable f) :
    RAMObservable (fun x => if p x then t x else f x) := by
  constructor <;> simp only [apply_ite] <;>
    first | exact ht.machine.ite hp hf.machine | exact ht.ids.ite hp hf.ids
          | exact ht.message.ite hp hf.message | exact ht.history.ite hp hf.history
          | exact ht.outputs.ite hp hf.outputs | exact ht.work.ite hp hf.work
          | exact ht.done_.ite hp hf.done_

private lemma observable_select {key : α → ℕ} {f : ℕ → α → InteractionState}
    (hkey : Measurable key) (hf : ∀ i, RAMObservable (f i)) :
    RAMObservable (fun x => f (key x) x) :=
  ⟨measurable_nat_select hkey (fun i => (hf i).machine),
   measurable_nat_select hkey (fun i => (hf i).ids),
   measurable_nat_select hkey (fun i => (hf i).message),
   measurable_nat_select hkey (fun i => (hf i).history),
   measurable_nat_select hkey (fun i => (hf i).outputs),
   measurable_nat_select hkey (fun i => (hf i).work),
   measurable_nat_select hkey (fun i => (hf i).done_)⟩

private lemma measurable_pair_nat {β γ} [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] {f : α → β} (hf : Measurable f)
    (g : β → γ) : Measurable (fun x => g (f x)) := (measurable_of_countable g).comp hf

private lemma measurable_packed_ids {s : α → ArithmeticState} (hs : Measurable s) (n : ℕ) :
    Measurable (fun x => (List.range n).flatMap (fun i =>
      [(s x).nm (3*i+1),(s x).nm (3*i+2),(s x).nm (3*i+3)])) := by
  induction n with
  | zero => simpa using (measurable_const : Measurable (fun _ : α => ([] : List ℕ)))
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append,List.flatMap_singleton]
    have a : Measurable (fun x => (s x).nm (3*n+1)) := by fun_prop
    have b : Measurable (fun x => (s x).nm (3*n+2)) := by fun_prop
    have c : Measurable (fun x => (s x).nm (3*n+3)) := by fun_prop
    exact measurable_pair_nat (ih.prodMk (a.prodMk (b.prodMk c)))
      (fun z => z.1 ++ [z.2.1,z.2.2.1,z.2.2.2])

theorem RAMObservable.query {s : α → InteractionState} (hs : RAMObservable s) :
    Measurable (fun x => queryPacket (s x)) := by
  let a := fun x => (s x).machine
  have ha : Measurable a := hs.machine
  let sz := fun x => (a x).nm 0
  have hsz : Measurable sz := by dsimp [sz]; fun_prop
  have hids := measurable_nat_select hsz (measurable_packed_ids ha)
  have hreal (n : ℕ) : Measurable (fun x => (List.range n).map (fun i => (a x).rm i)) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      simp only [List.range_succ,List.map_append,List.map_singleton]
      apply measurable_realList_append ih
      have hh : Measurable (fun x => ((a x).rm n, ([] : List ℝ))) := by fun_prop
      exact List.continuous_cons.measurable.comp hh
  have hweights := measurable_nat_select hsz hreal
  have hn := measurable_pair_nat ((hs.history.fst.prodMk hs.work).prodMk (hsz.prodMk hids))
    (fun z => z.1.1 ++ [z.1.2 + 1,z.2.1] ++ z.2.2)
  have hh := hn.prodMk ((measurable_realList_append hs.history.snd.fst hweights).prodMk hs.history.snd.snd)
  simpa [queryPacket,readOutput,List.flatMap_map,List.map_map,Function.comp_def,sz,a] using hh

private def deletionID (ids ns : List ℕ) (realLength : ℕ) : Option ℕ :=
  match ns,realLength with
  | [1,id],0 => if id ∈ ids then some id else none
  | _,_ => none

private lemma deliver_as_deletion (n m : ℕ) (G : Graph) (msg : EncodedUpdate) :
    deliver n m 0 true G msg =
      (deletionID (G.map Edge.id) msg.1 msg.2.length).map (fun id => G.filter (fun e => e.id ≠ id)) := by
  classical
  rcases msg with ⟨ns,rs⟩
  cases rs with
  | cons r rs =>
    unfold deliver
    split <;> simp [deletionID]
    all_goals simp_all
  | nil =>
    unfold deliver
    split
    · simp_all
    · rename_i id
      simp [deletionID,List.mem_map]
      split <;> simp_all
    · rename_i h
      cases ns with
      | nil => rfl
      | cons op ns =>
        cases op with
        | zero => rfl
        | succ op =>
          cases op with
          | succ _ => rfl
          | zero =>
            cases ns with
            | nil => rfl
            | cons id ns =>
              cases ns <;> simp_all [deletionID]

private noncomputable def afterYield (n m T : ℕ) (S : Strategy) (s : InteractionState) : InteractionState :=
  let pkt := queryPacket s
  let base := { s with
    machine := {s.machine with pc := s.machine.pc + 1}
    work := s.work + 1, history := pkt,
    outputs := s.outputs ++ [Snapshot.mk s.G (readOutput s.machine) (s.work+1)] }
  if T+1 ≤ base.outputs.length then {base with done := true}
  else match deliver n m 0 true s.G (S pkt) with
    | none => {base with done := true}
    | some G' => {base with
        G := G'
        message := S pkt
        history := (pkt.1 ++ (S pkt).1, pkt.2.1 ++ (S pkt).2, pkt.2.2)}

local instance : MeasurableSpace (Option ℕ) := ⊤
local instance : DiscreteMeasurableSpace (Option ℕ) := by
  change @DiscreteMeasurableSpace (Option ℕ) ⊤
  infer_instance

private lemma observable_afterYield (n m T : ℕ) {S : Strategy} {s : α → InteractionState}
    (hS : Measurable S) (hs : RAMObservable s) :
    RAMObservable (fun x => afterYield n m T S (s x)) := by
  classical
  let pkt := fun x => queryPacket (s x)
  let msg := fun x => S (pkt x)
  have hp : Measurable pkt := hs.query
  have hm : Measurable msg := hS.comp hp
  clear hS
  let oid := fun x => deletionID ((s x).G.map Edge.id) (msg x).1 (msg x).2.length
  have hid : Measurable oid := measurable_pair_nat
    (hs.ids.prodMk (hm.fst.prodMk (measurable_realList_length.comp hm.snd)))
    (fun z => deletionID z.1 z.2.1 z.2.2)
  let id := fun x => (oid x).getD 0
  have hi : Measurable id := measurable_pair_nat hid (fun o => o.getD 0)
  let base := fun x => {s x with
    machine := {(s x).machine with pc := (s x).machine.pc+1}
    work := (s x).work+1,history := pkt x,
    outputs := (s x).outputs ++ [Snapshot.mk (s x).G (readOutput (s x).machine) ((s x).work+1)]}
  have hb : RAMObservable base := by
    refine ⟨?_,hs.ids,hs.message,hp,?_,?_,hs.done_⟩
    · dsimp only [base]
      have hmach := hs.machine
      apply measurable_arithmetic_mk <;> fun_prop
    · simpa [base] using hs.outputs.add_const 1
    · exact hs.work.add_const 1
  have hdone : RAMObservable (fun x => {base x with done := true}) :=
    ⟨hb.machine,hb.ids,hb.message,hb.history,hb.outputs,hb.work,measurable_const⟩
  let continued := fun x => {base x with
    G := (s x).G.filter (fun e => e.id ≠ id x), message := msg x,
    history := ((pkt x).1 ++ (msg x).1,(pkt x).2.1 ++ (msg x).2,(pkt x).2.2)}
  have hc : RAMObservable continued := by
    refine ⟨hb.machine,?_,hm,?_,hb.outputs,hb.work,hb.done_⟩
    · have h := measurable_pair_nat (hs.ids.prodMk hi) (fun z => z.1.filter (fun j => j ≠ z.2))
      simpa only [continued,List.filter_map,Function.comp_def] using h
    · exact (measurable_pair_nat (hp.fst.prodMk hm.fst) (fun z => z.1 ++ z.2)).prodMk
        ((measurable_realList_append hp.snd.fst hm.snd).prodMk hp.snd.snd)
  have he : (fun x => afterYield n m T S (s x)) = fun x =>
      if T+1 ≤ (base x).outputs.length then {base x with done := true}
      else if oid x = none then {base x with done := true} else continued x := by
    funext x
    unfold afterYield
    change (if T+1 ≤ (base x).outputs.length then _ else match deliver n m 0 true (s x).G (msg x) with | none => _ | some _ => _) = _
    rw [deliver_as_deletion]
    change (if T+1 ≤ (base x).outputs.length then _ else match ((oid x).map (fun j => (s x).G.filter (fun e => e.id ≠ j))) with | none => _ | some _ => _) = _
    cases ho : oid x <;> simp [continued,id,ho,base,pkt,msg]
  rw [he]
  exact observable_ite (measurableSet_le measurable_const hb.outputs) hdone
    (observable_ite (measurableSet_eq_fun hid measurable_const) hdone hc)

private lemma observable_quiet {s : α → InteractionState} (hs : RAMObservable s)
    {a : α → ArithmeticState} (ha : Measurable a) :
    RAMObservable (fun x => {s x with machine := a x,work := (s x).work+1}) :=
  ⟨ha,hs.ids,hs.message,hs.history,hs.outputs,hs.work.add_const 1,hs.done_⟩

theorem RAMObservable.step {s : α → InteractionState} (hs : RAMObservable s)
    (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (hS : Measurable S) (tape : α → ℕ → ℝ) (htape : Measurable tape) :
    RAMObservable (fun x => onlineStep P n m 0 T η G true S (tape x) (s x)) := by
  classical
  have hmach := hs.machine
  have stepAt (i : ℕ) :
      RAMObservable (fun x => onlineStep P n m 0 T η G true S (tape x)
        {s x with machine := {(s x).machine with pc := i}}) := by
    let t := fun x => {s x with machine := {(s x).machine with pc := i}}
    have ht : RAMObservable t := by
      refine ⟨?_,hs.ids,hs.message,hs.history,hs.outputs,hs.work,hs.done_⟩
      clear hS
      dsimp [t]; apply measurable_arithmetic_mk <;> fun_prop
    have hm := ht.machine
    have hmessage := ht.message
    have paused : MeasurableSet {x | (t x).done ∨ (t x).machine.halted} :=
      (measurableSet_eq_fun ht.done_ measurable_const).union
        (measurableSet_eq_fun (measurable_arithmetic_halted.comp hm) measurable_const)
    change RAMObservable (fun x => onlineStep P n m 0 T η G true S (tape x) (t x))
    unfold onlineStep
    dsimp only
    apply observable_ite paused ht
    simp only [show ∀ x, (t x).machine.pc = i from fun _ => rfl]
    cases he : P[i]? with
    | none =>
      clear hS
      apply observable_quiet ht
      apply measurable_arithmetic_mk <;> fun_prop
    | some op => cases op with
      | core op =>
        apply observable_quiet ht
        exact (measurable_arithmeticStep _).comp hm
      | inputNat d a =>
        clear hS
        dsimp only
        apply observable_quiet ht
        apply measurable_arithmetic_mk <;> first | fun_prop | skip
      | inputReal d a =>
        clear hS
        dsimp only
        apply observable_quiet ht
        apply measurable_arithmetic_mk <;> first | fun_prop | skip
        apply measurable_register_write (measurable_arithmetic_rr.comp hm) measurable_const
        apply measurable_pair_nat (g := fun j => (initialRealInput η G)[j]?.getD 0)
        fun_prop
      | updateNat d a =>
        clear hS
        dsimp only
        apply observable_quiet ht
        apply measurable_arithmetic_mk <;> first | fun_prop | skip
      | updateReal d a =>
        clear hS
        dsimp only
        apply observable_quiet ht
        apply measurable_arithmetic_mk <;> first | fun_prop | skip
        apply measurable_register_write (measurable_arithmetic_rr.comp hm) measurable_const
        simpa only [List.getD_eq_getElem?_getD] using
          measurable_realList_getD hmessage.snd (show Measurable (fun x => (t x).machine.nr a) by fun_prop)
      | uniform d =>
        clear hS
        dsimp only
        have hy := measurable_register_read htape (measurable_realList_length.comp ht.history.snd.snd)
        refine ⟨?_,ht.ids,ht.message,?_,ht.outputs,ht.work.add_const 1,ht.done_⟩
        · apply measurable_arithmetic_mk <;> first | exact measurable_register_write (measurable_arithmetic_rr.comp hm) measurable_const hy | fun_prop
        · refine ht.history.fst.prodMk (ht.history.snd.fst.prodMk (measurable_realList_append ht.history.snd.snd ?_))
          exact List.continuous_cons.measurable.comp (hy.prodMk (measurable_const (a := ([] : List ℝ))))
      | yield => exact observable_afterYield n m T hS ht
  have hfinal := observable_select (measurable_arithmetic_pc.comp hmach) stepAt
  exact hfinal

theorem interaction_observable (P : OnlineProgram) (n m T k : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (hS : Measurable S) (tape : α → ℕ → ℝ) (htape : Measurable tape) :
    RAMObservable (fun x => interaction P n m 0 T η G true S (tape x) k) := by
  induction k with
  | zero =>
    change RAMObservable (fun _ : α => ({G := G} : InteractionState))
    constructor <;> apply measurable_const
  | succ k ih =>
    unfold interaction
    simp only [Function.iterate_succ_apply']
    exact ih.step P n m T η G S hS tape htape

end AdaptiveRefresh.Main.RAMImplementation.Observability
open MeasureTheory VehicleRoutingSurvey.Routing AdaptiveRefresh.Main
open AdaptiveRefresh.Main.RAMImplementation
theorem solution {α : Type*} [MeasurableSpace α] (P : OnlineProgram) (n m T k : ℕ)
    (η : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tape : α → ℕ → ℝ) (htape : Measurable tape) :
    let s := fun x => interaction P n m 0 T η G true S (tape x) k
    Measurable (fun x => (s x).done) ∧ Measurable (fun x => (s x).machine.halted) ∧
      Measurable (fun x => (s x).machine.pc) ∧ Measurable (fun x => (s x).machine.nr 40) ∧
      Measurable (fun x => (s x).history.2.2.length) ∧ Measurable (fun x => queryPacket (s x)) := by
  let h := Observability.interaction_observable P n m T k η G S hS tape htape
  exact ⟨h.done_, Observability.measurable_arithmetic_halted.comp h.machine,
    Observability.measurable_arithmetic_pc.comp h.machine,
    (measurable_pi_apply 40).comp (Observability.measurable_arithmetic_nr.comp h.machine),
    Observability.measurable_realList_length.comp h.history.snd.snd, h.query⟩
