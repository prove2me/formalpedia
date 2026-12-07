-- Prove2me | solution 1 for PvsNP.NativeSelfFeed.feed_computable_tidily_in_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T08:28:18.692239+00:00
-- url     : https://prove2.me/submissions/c2679522-39b6-4217-a89b-1c6ad46c0e59

import Definitions.hex_e4.hex_4f.Def_PvsNP_NativeSelfFeed
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_b2.hex_1d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_PolyTime

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PvsNP.NativeSelfFeed

open Turing.MultiTapeTM.Universal

inductive Valid (d : Desc) : List Bool → ℕ → List Tape → Plan → Prop
  | nil (q : ℕ) (tapes : List Tape) : Valid d [] q tapes ⟨[], q, tapes⟩
  | cons {bit : Bool} {rest : List Bool} {q next : ℕ} {tapes : List Tape}
      {row : Row} {tail : Plan}
      (found : lookup d q tapes bit = some row) (advance : row.2.inputTape = .pos)
      (live : row.2.state = some next)
      (later : Valid d rest next (applyTapes tapes row.2.workTapes) tail) :
      Valid d (bit :: rest) q tapes {tail with rows := row :: tail.rows}

theorem collect_valid (d : Desc) {front : List Bool} {q : ℕ} {tapes : List Tape} {plan : Plan}
    (captured : collect d front q tapes = some plan) : Valid d front q tapes plan := by
  induction front generalizing q tapes plan with
  | nil =>
    have same : (⟨[], q, tapes⟩ : Plan) = plan := Option.some.inj captured
    subst plan
    exact Valid.nil q tapes
  | cons bit rest previous =>
    cases found : lookup d q tapes bit with
    | none => simp [collect, found] at captured
    | some row =>
      by_cases advance : row.2.inputTape = .pos
      · cases live : row.2.state with
        | none => simp [collect, found, advance, live] at captured
        | some next =>
          cases later : collect d rest next (applyTapes tapes row.2.workTapes) with
          | none => simp [collect, found, advance, live, later] at captured
          | some tail =>
            have same : {tail with rows := row :: tail.rows} = plan := by
              simpa [collect, found, advance, live, later] using captured
            subst plan
            exact Valid.cons found advance live (previous later)
      · have impossible : collect d (bit :: rest) q tapes = none := by
          rw [collect, found]
          change (if row.2.inputTape = .pos then _ else none) = none
          rw [if_neg advance]
        rw [impossible] at captured
        cases captured

theorem Valid.length {d : Desc} {front : List Bool} {q : ℕ} {tapes : List Tape} {plan : Plan}
    (valid : Valid d front q tapes plan) : plan.rows.length = front.length := by
  induction valid with
  | nil => rfl
  | cons _ _ _ _ previous => simp [previous]

end PvsNP.NativeSelfFeed

namespace PvsNP.NativeEncodingFields

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open ComputableTidilyInPolyTime

abbrev eRow : (Key × Act) ↪ List Bool := encPair eKey eAct
abbrev eTable : List (Key × Act) ↪ List Bool := encList eRow

abbrev DescFields := ℕ × ℕ × List (Key × Act)
abbrev KeyFields := ℕ × Option ℕ × List (Option ℕ)
abbrev ActFields := SignType × List TapeAct × Option ℕ × Option ℕ

abbrev eDescFields : DescFields ↪ List Bool :=
  encPair encUnary (encPair encUnary eTable)
abbrev eKeyFields : KeyFields ↪ List Bool :=
  encPair encUnary (encPair eSym (encList eSym))
abbrev eActFields : ActFields ↪ List Bool :=
  encPair encSign (encPair (encList eTA) (encPair eSym eSym))

theorem descFields : ComputableTidilyInPolyTime
    (fun d : Desc => (d.tapes, d.q₀, d.table)) eDesc eDescFields :=
  .of_eq fun _ => rfl

theorem descFromFields : ComputableTidilyInPolyTime
    (fun p : DescFields => Desc.mk p.1 p.2.1 p.2.2) eDescFields eDesc :=
  .of_eq fun _ => rfl

theorem keyFields : ComputableTidilyInPolyTime
    (fun k : Key => (k.state, k.input, k.work)) eKey eKeyFields :=
  .of_eq fun _ => rfl

theorem keyFromFields : ComputableTidilyInPolyTime
    (fun p : KeyFields => Key.mk p.1 p.2.1 p.2.2) eKeyFields eKey :=
  .of_eq fun _ => rfl

theorem actFields : ComputableTidilyInPolyTime
    (fun a : Act => (a.inputTape, a.workTapes, a.output, a.state)) eAct eActFields :=
  .of_eq fun _ => rfl

theorem actFromFields : ComputableTidilyInPolyTime
    (fun p : ActFields => Act.mk p.1 p.2.1 p.2.2.1 p.2.2.2) eActFields eAct :=
  .of_eq fun _ => rfl

@[fun_prop] theorem tapes : ComputableTidilyInPolyTime Desc.tapes eDesc encUnary :=
  (fst encUnary (encPair encUnary eTable)).comp descFields

@[fun_prop] theorem q₀ : ComputableTidilyInPolyTime Desc.q₀ eDesc encUnary :=
  (snd encUnary (encPair encUnary eTable)).fst'.comp descFields

@[fun_prop] theorem table : ComputableTidilyInPolyTime Desc.table eDesc eTable :=
  (snd encUnary (encPair encUnary eTable)).snd'.comp descFields

@[fun_prop] theorem keyState : ComputableTidilyInPolyTime Key.state eKey encUnary :=
  (fst encUnary (encPair eSym (encList eSym))).comp keyFields

@[fun_prop] theorem keyWork : ComputableTidilyInPolyTime Key.work eKey (encList eSym) :=
  (snd encUnary (encPair eSym (encList eSym))).snd'.comp keyFields

@[fun_prop] theorem actMotion : ComputableTidilyInPolyTime Act.inputTape eAct encSign :=
  (fst encSign (encPair (encList eTA) (encPair eSym eSym))).comp actFields

@[fun_prop] theorem actWork : ComputableTidilyInPolyTime Act.workTapes eAct (encList eTA) :=
  (snd encSign (encPair (encList eTA) (encPair eSym eSym))).fst'.comp actFields

@[fun_prop] theorem actOutput : ComputableTidilyInPolyTime Act.output eAct eSym :=
  (snd encSign (encPair (encList eTA) (encPair eSym eSym))).snd'.fst'.comp actFields

@[fun_prop] theorem actState : ComputableTidilyInPolyTime Act.state eAct eSym :=
  (snd encSign (encPair (encList eTA) (encPair eSym eSym))).snd'.snd'.comp actFields

end PvsNP.NativeEncodingFields

namespace PvsNP.NativeFeedTrace

open Turing.MultiTapeTM.Universal
open PvsNP.NativeSelfFeed

/-- An advancing live transition emits its row index. Other transitions halt silently. -/
def markAction (a : Act) (index : ℕ) : Act :=
  if a.inputTape = .pos ∧ a.state.isSome = true then {a with output := some index}
  else {a with output := none, state := none}

def markRow (p : Row × ℕ) : Row :=
  (p.1.1, markAction p.1.2 p.2)

def markDesc (d : Desc) : Desc :=
  {d with table := d.table.zipIdx.map markRow}

def log (d : Desc) (front : List Bool) : List ℕ :=
  (simulate (markDesc d) (front.map Bool.toNat) front.length).1

private def indexed (d : Desc) (key : Key) : Option (Row × ℕ) :=
  d.table.zipIdx.find? (·.1.1 = key)

private theorem marked_lookup (d : Desc) (key : Key) :
    (markDesc d).table.find? (·.1 = key) = (indexed d key).map markRow := by
  simp only [markDesc, indexed, List.find?_map, Function.comp_apply]
  rfl

private theorem original_lookup (d : Desc) (q : ℕ) (tapes : List Tape) (bit : Bool) :
    lookup d q tapes bit = (indexed d ⟨q, some bit.toNat, tapes.map Tape.read⟩).map Prod.fst := by
  let p : Row → Bool := (·.1 = ⟨q, some bit.toNat, tapes.map Tape.read⟩)
  have hz : d.table.zipIdx.map Prod.fst = d.table := List.zipIdx_map_fst 0 d.table
  change d.table.find? p = (indexed d _).map Prod.fst
  calc
    d.table.find? p = (d.table.zipIdx.map Prod.fst).find? p := congrArg (List.find? p) hz.symm
    _ = (indexed d _).map Prod.fst := List.find?_map

private theorem halted_output (d : Desc) (input : List ℕ) (s : SCfg × List ℕ)
    (halt : s.1.state = none) (steps : ℕ) :
    (stepOut d input)^[steps] s = s := by
  apply Function.iterate_fixed
  rcases s with ⟨⟨state, ip, tapes⟩, out⟩
  change state = none at halt
  subst state
  simp [stepOut, step]

private theorem prefix_log (d : Desc) (front : List Bool) (prior : List ℕ)
    (q : ℕ) (tapes : List Tape) (out : List ℕ) :
    let next := (stepOut (markDesc d) (prior ++ front.map Bool.toNat))^[front.length]
      (⟨some q, prior.length + 1, tapes⟩, out)
    ∃ ids : List ℕ, next.2 = out ++ ids ∧
      match collect d front q tapes with
      | none => ids.length < front.length
      | some plan => ids.length = front.length ∧
        (ids.map fun i => d.table[i]?) = plan.rows.map some := by
  induction front generalizing prior q tapes out with
  | nil => exact ⟨[], by simp, by simp [collect]⟩
  | cons bit rest ih =>
    let raw := prior ++ (bit :: rest).map Bool.toNat
    let key : Key := ⟨q, some bit.toNat, tapes.map Tape.read⟩
    let before : SCfg × List ℕ := (⟨some q, prior.length+1, tapes⟩, out)
    have agenda : raw = (prior ++ [bit.toNat]) ++ rest.map Bool.toNat := by
      simp [raw, List.append_assoc]
    have read : inputSymbol raw (prior.length+1) = some bit.toNat := by
      simp [inputSymbol, raw]
    have readStep : step (markDesc d) raw before.1 =
        (match (indexed d key).map markRow with
        | none => ({before.1 with state := none}, none)
        | some e =>
          (⟨e.2.state, moveInput (prior.length+1) (some bit.toNat) e.2.inputTape,
            applyTapes tapes e.2.workTapes⟩, e.2.output)) := by
      rw [step_eq_stepWith]
      change stepWith (markDesc d) before.1 (inputSymbol raw (prior.length+1)) = _
      rw [read]
      change (match (markDesc d).table.find? (·.1 = key) with
        | none => ({before.1 with state := none}, none)
        | some e => (⟨e.2.state, moveInput (prior.length+1) (some bit.toNat) e.2.inputTape,
          applyTapes tapes e.2.workTapes⟩, e.2.output)) = _
      simp only [marked_lookup]
      rfl
    have looked : lookup d q tapes bit = (indexed d key).map Prod.fst :=
      original_lookup d q tapes bit
    change ∃ ids : List ℕ, (((stepOut (markDesc d) raw)^[rest.length+1]) before).2 =
        out ++ ids ∧ _
    rw [Function.iterate_succ_apply]
    cases found : indexed d key with
    | none =>
      have first : stepOut (markDesc d) raw before = ({before.1 with state := none}, out) := by
        simp [stepOut, readStep, found, before]
      rw [first, halted_output _ _ _ rfl]
      exact ⟨[], by simp, by simp [collect, looked, found]⟩
    | some hit =>
      have lookup_hit : lookup d q tapes bit = some hit.1 := by simp [looked, found]
      have original_at : d.table[hit.2]? = some hit.1 :=
        List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
      by_cases advancing : hit.1.2.inputTape = .pos
      · cases live : hit.1.2.state with
        | none =>
          have marked : markAction hit.1.2 hit.2 = {hit.1.2 with output := none, state := none} := by
            simp [markAction, live]
          have first : stepOut (markDesc d) raw before =
              (⟨none, prior.length+2, applyTapes tapes hit.1.2.workTapes⟩, out) := by
            simp [stepOut, readStep, found, markRow, marked, advancing, moveInput, before,
              Nat.add_assoc]
          rw [first, halted_output _ _ _ rfl]
          exact ⟨[], by simp, by simp [collect, lookup_hit, advancing, live]⟩
        | some next =>
          have marked : markAction hit.1.2 hit.2 = {hit.1.2 with output := some hit.2} := by
            simp [markAction, advancing, live]
          have first : stepOut (markDesc d) raw before =
              (⟨some next, (prior ++ [bit.toNat]).length+1, applyTapes tapes hit.1.2.workTapes⟩,
                out ++ [hit.2]) := by
            simp [stepOut, readStep, found, markRow, marked, advancing, live, moveInput, before,
              Nat.add_assoc]
          rw [first, agenda]
          obtain ⟨ids, wrote, description⟩ :=
            ih (prior ++ [bit.toNat]) next (applyTapes tapes hit.1.2.workTapes) (out ++ [hit.2])
          refine ⟨hit.2 :: ids, by simpa [List.append_assoc] using wrote, ?_⟩
          cases hc : collect d rest next (applyTapes tapes hit.1.2.workTapes) with
          | none =>
            simpa [collect, lookup_hit, advancing, live, hc] using description
          | some plan =>
            simp [hc] at description
            simp [collect, lookup_hit, advancing, live, hc, original_at, description.1,
              description.2]
      · have marked : markAction hit.1.2 hit.2 = {hit.1.2 with output := none, state := none} := by
          exact if_neg (fun good => advancing good.1)
        have first : stepOut (markDesc d) raw before =
            (⟨none, moveInput (prior.length+1) (some bit.toNat) hit.1.2.inputTape,
              applyTapes tapes hit.1.2.workTapes⟩, out) := by
          simp [stepOut, readStep, found, markRow, marked, before]
        rw [first, halted_output _ _ _ rfl]
        have rejected : collect d (bit :: rest) q tapes = none := by
          rw [collect, lookup_hit]
          change (if hit.1.2.inputTape = .pos then _ else none) = none
          rw [if_neg advancing]
        exact ⟨[], by simp, by simp [rejected]⟩

theorem log_success (d : Desc) (front : List Bool) (plan : Plan)
    (captured : collect d front d.q₀ (init d).workTapes = some plan) :
    (log d front).length = front.length ∧
      ((log d front).map fun i => d.table[i]?) = plan.rows.map some := by
  obtain ⟨ids, wrote, description⟩ := prefix_log d front [] d.q₀ (init d).workTapes []
  have same : log d front = ids := by simpa [log, simulate, init, markDesc] using wrote
  rw [same]
  simpa [captured] using description

theorem log_rows (d : Desc) (front : List Bool) (plan : Plan)
    (captured : collect d front d.q₀ (init d).workTapes = some plan) :
    (log d front).filterMap (fun i => d.table[i]?) = plan.rows := by
  have matching := (log_success d front plan captured).2
  have filtered := congrArg (List.filterMap (id : Option Row → Option Row)) matching
  simpa [List.filterMap_map, Function.comp_def] using filtered

private theorem valid_target_eq_some {d : Desc} {front : List Bool} {q : ℕ}
    {tapes : List Tape} {plan : Plan} (valid : Valid d front q tapes plan) :
    (plan.rows.getLast?.map (fun row => row.2.state)).getD (some q) = some plan.target := by
  induction valid with
  | nil => rfl
  | @cons bit rest q next tapes row tail found advance live later previous =>
    change ((row :: tail.rows).getLast?.map (fun row => row.2.state)).getD (some q) =
      some tail.target
    cases h : tail.rows with
    | nil => simpa [h, live] using previous
    | cons head remaining =>
      rw [List.getLast?_cons_of_ne_nil (by simp)]
      simpa [h, List.getLast?_cons] using previous

private theorem valid_target {d : Desc} {front : List Bool} {q : ℕ} {tapes : List Tape}
    {plan : Plan} (valid : Valid d front q tapes plan) :
    (plan.rows.getLast?.bind (fun row => row.2.state)).getD q = plan.target := by
  have h := valid_target_eq_some valid
  cases rows : plan.rows.getLast? with
  | none => simpa [rows] using h
  | some row =>
    have state : row.2.state = some plan.target := by simpa [rows] using h
    simp [state]

theorem collect_target (d : Desc) (front : List Bool) (plan : Plan)
    (captured : collect d front d.q₀ (init d).workTapes = some plan) :
    (plan.rows.getLast?.bind (fun row => row.2.state)).getD d.q₀ = plan.target :=
  valid_target (collect_valid d captured)

theorem log_failure (d : Desc) (front : List Bool)
    (missed : collect d front d.q₀ (init d).workTapes = none) :
    (log d front).length < front.length := by
  obtain ⟨ids, wrote, description⟩ := prefix_log d front [] d.q₀ (init d).workTapes []
  have same : log d front = ids := by simpa [log, simulate, init, markDesc] using wrote
  rw [same]
  simpa [missed] using description

/-- An implementation using one bounded native simulation, then only the row trace. -/
def feedFromLog (d : Desc) (front : List Bool) : Desc :=
  let ids := log d front
  if ids.length = front.length then
    let rows := ids.filterMap (fun i => d.table[i]?)
    let target := (rows.getLast?.bind (fun row => row.2.state)).getD d.q₀
    linked d (entry (fresh d) target rows) (scriptRows target (fresh d) rows)
  else d

theorem feedFromLog_eq (d : Desc) (front : List Bool) :
    feedFromLog d front = feed d front := by
  unfold feedFromLog feed
  cases captured : collect d front d.q₀ (init d).workTapes with
  | none =>
    have short := log_failure d front captured
    rw [if_neg (Nat.ne_of_lt short)]
  | some plan =>
    have complete := (log_success d front plan captured).1
    simp only [if_pos complete, log_rows d front plan captured,
      collect_target d front plan captured, build]

end PvsNP.NativeFeedTrace

namespace PvsNP.NativeFeedScript

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open PvsNP.NativeSelfFeed PvsNP.NativeEncodingFields
open ComputableTidilyInPolyTime

private theorem le_unary_list_size {value : ℕ} {values : List ℕ} (present : value ∈ values) :
    value ≤ (encList encUnary values).length := by
  induction values with
  | nil => simp at present
  | cons a rest ih =>
    rcases List.mem_cons.mp present with rfl | further
    · simp [encList_cons, length_frame, encUnary_apply]
      omega
    · have smaller := ih further
      simp only [encList_cons, List.length_append]
      omega

private theorem unarySum_tidy : ComputableTidilyInPolyTime List.sum (encList encUnary) encUnary := by
  have step : ComputableTidilyInPolyTime
      (fun p : (Bool × ℕ) × ℕ => p.1.2 + p.2)
      (encPair (encPair encBool encUnary) encUnary) encUnary :=
    unary_add.comp ((fst (encPair encBool encUnary) encUnary).snd'.prod (snd _ _))
  have folded := foldlWith_of_bounded_growth (step := fun (_ : Bool) a b => a+b)
    (const (encIn := encList encUnary) false) id' (const 0) step
    (growth := fun values => (encList encUnary values).length)
    (.of_forall_le 1 1 fun _ => by simp) (by
      intro values state value present
      simpa [encUnary_apply] using Nat.add_le_add_left (le_unary_list_size present) state)
  have sumEq (values : List ℕ) (acc : ℕ) : values.foldl (·+·) acc = acc + values.sum := by
    induction values generalizing acc with
    | nil => simp
    | cons n rest ih => simp [ih, Nat.add_assoc]
  exact folded.of_enc_eq fun values => by simp [sumEq]

theorem fresh_tidy : ComputableTidilyInPolyTime fresh eDesc encUnary := by
  have rowValue : ComputableTidilyInPolyTime
      (fun row : Row => row.1.state + row.2.state.getD 0) eRow encUnary :=
    unary_add.comp ((keyState.comp (fst eKey eAct)).prod
      (optionGetDWithInput (actState.comp (snd eKey eAct)) (const 0)))
  have sum := unarySum_tidy.comp ((map rowValue).comp table)
  have total := unary_add.comp (q₀.prod sum)
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp total

abbrev ScriptInput := ℕ × ℕ × List Row
abbrev encScriptInput : ScriptInput ↪ List Bool := encPair encUnary (encPair encUnary eTable)
abbrev HeldInput := ℕ × ℕ × Row
abbrev encHeldInput : HeldInput ↪ List Bool := encPair encUnary (encPair encUnary eRow)

private theorem heldRows_tidy : ComputableTidilyInPolyTime
    (fun x : HeldInput => heldRows x.1 x.2.1 x.2.2) encHeldInput eTable := by
  have stage := fst encUnary (encPair encUnary eRow)
  have dest := (snd encUnary (encPair encUnary eRow)).fst'
  have row := (snd encUnary (encPair encUnary eRow)).snd'
  have reads := keyWork.comp ((fst eKey eAct).comp row)
  have action := (snd eKey eAct).comp row
  have writes := actWork.comp action
  have output := actOutput.comp action
  have next := (optionSome encUnary).comp dest
  have held := actFromFields.comp ((const (0 : SignType)).prod (writes.prod (output.prod next)))
  have pair (input : Option ℕ) :=
    (keyFromFields.comp (stage.prod ((const input).prod reads))).prod held
  exact cons' (pair none) (cons' (pair (some 0)) (cons' (pair (some 1)) (const [])))

def selectedRows (x : ScriptInput) (item : Row × ℕ) : List Row :=
  let stage := x.2.1 + item.2
  let dest := if item.2+1 < x.2.2.length then stage+1 else x.1
  heldRows stage dest item.1

def numberedScript (x : ScriptInput) : List Row :=
  x.2.2.zipIdx.flatMap (selectedRows x)

private theorem numberedScript_tidy : ComputableTidilyInPolyTime
    numberedScript encScriptInput eTable := by
  have input := fst encScriptInput (encPair eRow encUnary)
  have item := snd encScriptInput (encPair eRow encUnary)
  have start := ((snd encUnary (encPair encUnary eTable)).fst').comp input
  have target := (fst encUnary (encPair encUnary eTable)).comp input
  have len := (length_list eRow).comp (((snd encUnary (encPair encUnary eTable)).snd').comp input)
  have index := (snd eRow encUnary).comp item
  have row := (fst eRow encUnary).comp item
  have inc := ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime
  have stage := unary_add.comp (start.prod index)
  have dest := ite_decide (unary_lt.comp ((inc.comp index).prod len)) (inc.comp stage) target
  have body : ComputableTidilyInPolyTime
      (fun p : ScriptInput × (Row × ℕ) => selectedRows p.1 p.2)
      (encPair encScriptInput (encPair eRow encUnary)) eTable :=
    by
      have h := heldRows_tidy.comp (stage.prod (dest.prod row))
      simpa only [selectedRows, Function.comp_def] using h
  have items : ComputableTidilyInPolyTime (fun x : ScriptInput => x.2.2.zipIdx)
      encScriptInput (encList (encPair eRow encUnary)) :=
    (zipIdx eRow).comp ((snd encUnary (encPair encUnary eTable)).snd')
  exact flatMapWithInput (f := selectedRows) items body

private theorem scriptRows_zipIdx (target base offset : ℕ) (rows : List Row) :
    scriptRows target (base + offset) rows =
      (rows.zipIdx offset).flatMap (fun item =>
        heldRows (base + item.2)
          (if item.2 + 1 < offset + rows.length then base + item.2 + 1 else target) item.1) := by
  induction rows generalizing offset with
  | nil => rfl
  | cons row rest ih =>
    rw [scriptRows, List.zipIdx_cons, List.flatMap_cons]
    have nextStart : base + offset + 1 = base + (offset+1) := by omega
    have total : offset + (row :: rest).length = offset+1+rest.length := by simp; omega
    rw [nextStart, ih (offset+1), total]
    have nextDest : entry (base + (offset+1)) target rest =
        if offset + 1 < offset + 1 + rest.length then base + offset + 1 else target := by
      cases rest <;> simp [entry, Nat.add_assoc]
    rw [nextDest]
    rfl

theorem scriptRows_tidy :
    ComputableTidilyInPolyTime (fun x : ScriptInput => scriptRows x.1 x.2.1 x.2.2)
      encScriptInput eTable := by
  apply numberedScript_tidy.of_enc_eq
  intro x
  have h := congrArg eTable (scriptRows_zipIdx x.1 x.2.1 0 x.2.2)
  change eTable (scriptRows x.1 x.2.1 x.2.2) = eTable
    (x.2.2.zipIdx.flatMap fun item => heldRows (x.2.1 + item.2)
      (if item.2+1 < x.2.2.length then x.2.1 + item.2 + 1 else x.1) item.1)
  simpa only [Nat.add_zero, Nat.zero_add] using h

theorem makeDesc_tidy :
    ComputableTidilyInPolyTime
      (fun x : Desc × (ℕ × List Row) =>
        linked x.1 (entry (fresh x.1) x.2.1 x.2.2)
          (scriptRows x.2.1 (fresh x.1) x.2.2))
      (encPair eDesc (encPair encUnary eTable)) eDesc := by
  have source := fst eDesc (encPair encUnary eTable)
  have plan := snd eDesc (encPair encUnary eTable)
  have endState := (fst encUnary eTable).comp plan
  have rows := (snd encUnary eTable).comp plan
  have start := fresh_tidy.comp source
  have head := ite' ((listIsEmpty (encA := eRow)).comp rows) endState start
  have generated := scriptRows_tidy.comp (endState.prod (start.prod rows))
  have actions := listAppend' generated (table.comp source)
  exact descFromFields.comp ((tapes.comp source).prod (head.prod actions))

end PvsNP.NativeFeedScript

namespace PvsNP.NativeSelfFeed

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open PvsNP.NativeEncodingFields PvsNP.NativeFeedScript PvsNP.NativeFeedTrace
open ComputableTidilyInPolyTime

abbrev FeedInput := Desc × List Bool
abbrev encFeedInput : FeedInput ↪ List Bool := encPair eDesc encBits

private theorem markAction_tidy : ComputableTidilyInPolyTime
    (fun p : Act × ℕ => markAction p.1 p.2) (encPair eAct encUnary) eAct := by
  have motion := actMotion.comp (fst eAct encUnary)
  have work := actWork.comp (fst eAct encUnary)
  have next := actState.comp (fst eAct encUnary)
  have report := (optionSome encUnary).comp (snd eAct encUnary)
  have positive := decide_eq' motion (const SignType.pos)
  have both : ComputableTidilyInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := of_finite _
  have accepted := actFromFields.comp (motion.prod (work.prod (report.prod next)))
  have rejected := actFromFields.comp (motion.prod (work.prod ((const none).prod (const none))))
  simpa only [markAction, Bool.and_eq_true, decide_eq_true_eq, Function.comp_def] using
    ite' (both.comp (positive.prod next.optionIsSome)) accepted rejected

theorem markDesc_tidy : ComputableTidilyInPolyTime markDesc eDesc eDesc := by
  have row := fst eRow encUnary
  have update : ComputableTidilyInPolyTime markRow (encPair eRow encUnary) eRow :=
    ((fst eKey eAct).comp row).prod
      (markAction_tidy.comp (((snd eKey eAct).comp row).prod (snd eRow encUnary)))
  have updated := (map update).comp ((zipIdx eRow).comp table)
  exact descFromFields.comp (tapes.prod (q₀.prod updated))

theorem traceLog_tidy : ComputableTidilyInPolyTime
    (fun x : FeedInput => log x.1 x.2) encFeedInput (encList encUnary) := by
  have front := snd eDesc encBits
  have machine := markDesc_tidy.comp (fst eDesc encBits)
  have input := computableTidilyInPolyTime_map_eBit.comp front
  have cutoff := length_bits.comp front
  have run := computableTidilyInPolyTime_universal.comp (machine.prod (input.prod cutoff))
  exact (fst (encList encUnary) encBool).comp run

private theorem traceRows_tidy : ComputableTidilyInPolyTime
    (fun x : FeedInput => (log x.1 x.2).filterMap (fun i => x.1.table[i]?))
    encFeedInput eTable := by
  have source := (fst eDesc encBits).comp (fst encFeedInput encUnary)
  have index := snd encFeedInput encUnary
  have row : ComputableTidilyInPolyTime (fun p : FeedInput × ℕ => p.1.1.table[p.2]?)
      (encPair encFeedInput encUnary) (encOption eRow) :=
    ComputableTidilyInPolyTime.getElem? (table.comp source) index
  have found := cons' (snd (encPair encFeedInput encUnary) eRow) (const [])
  have body := optionElimWithInput (body := fun _ item => [item]) row (const []) found
  have flat := flatMapWithInput
    (f := fun (x : FeedInput) i => (x.1.table[i]?).elim [] (fun item => [item]))
    traceLog_tidy body
  apply flat.of_enc_eq
  intro x
  have same (indices : List ℕ) :
      indices.filterMap (fun i => x.1.table[i]?) =
        indices.flatMap (fun i => (x.1.table[i]?).elim [] (fun item => [item])) := by
    induction indices with
    | nil => rfl
    | cons index rest ih =>
      cases h : x.1.table[index]? <;> simp [h, ih]
  exact congrArg eTable (same _)

private theorem target_tidy : ComputableTidilyInPolyTime
    (fun x : Desc × List Row => (x.2.getLast?.bind (fun row => row.2.state)).getD x.1.q₀)
    (encPair eDesc eTable) encUnary := by
  have last := (head? eRow).comp ((listReverse eRow).comp (snd eDesc eTable))
  have state := actState.comp ((snd eKey eAct).comp (snd (encPair eDesc eTable) eRow))
  have next := optionElimWithInput (body := fun _ row => row.2.state) last (const none) state
  have result := optionGetDWithInput next (q₀.comp (fst eDesc eTable))
  apply result.of_enc_eq
  intro x
  change encUnary _ = encUnary
    (((x.2.reverse.head?).elim none (fun row => row.2.state)).getD x.1.q₀)
  rw [List.head?_reverse]
  cases x.2.getLast? <;> rfl

theorem feed_tidy : ComputableTidilyInPolyTime (fun x : FeedInput => feed x.1 x.2)
    encFeedInput eDesc := by
  have source := fst eDesc encBits
  have coherent := decide_eq' ((length_list encUnary).comp traceLog_tidy)
    (length_bits.comp (snd eDesc encBits))
  have target := target_tidy.comp (source.prod traceRows_tidy)
  have rewriteDesc := makeDesc_tidy.comp (source.prod (target.prod traceRows_tidy))
  have work := ite_decide coherent rewriteDesc source
  exact work.of_enc_eq fun x => congrArg eDesc (feedFromLog_eq x.1 x.2).symm

end PvsNP.NativeSelfFeed

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

theorem solution :
    ComputableTidilyInPolyTime
      (fun x : Desc × List Bool => PvsNP.NativeSelfFeed.feed x.1 x.2)
      (encPair eDesc encBits) eDesc :=
  PvsNP.NativeSelfFeed.feed_tidy

#print axioms solution
