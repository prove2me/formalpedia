-- Prove2me | solution 1 for EulerianLE.corollary_14
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T14:18:16.889298+00:00
-- url     : https://prove2.me/submissions/f976a638-4e58-4c3f-9e35-e1750547dda1

import Definitions.hex_35.hex_5e.Def_EulerianLE_Code
import Definitions.hex_62.hex_a1.Def_EulerianLE_IsComposable
import Definitions.hex_01.hex_35.Def_EulerianLE_LReach
import Definitions.hex_70.hex_c5.Def_EulerianLE_Run
import Definitions.hex_18.hex_7f.Def_EulerianLE_ValidConfig
import Definitions.hex_a6.hex_1b.Def_EulerianLE_chunkCode
import Definitions.hex_db.hex_dd.Def_EulerianLE_relayTrail
import Mathlib

section
namespace EulerianLE
namespace MachineProjection
variable {G : Network} {O : G.V → Type} {P Q : ∀ v, NodeProg (G.deg v) (O v)}

/-- The richer program may retain private history. Forgetting it must commute
with each instruction, including the continuation chosen by a queue test. -/
structure Map (P Q : ∀ v, NodeProg (G.deg v) (O v)) where
  state : ∀ v, (P v).State → (Q v).State
  init : ∀ v, state v (P v).init = (Q v).init
  instr : ∀ v s, ((P v).step s).map (state v) = (Q v).step (state v s)

variable (m : Map P Q)

def stat (v : G.V) : Status (P v).State (O v) → Status (Q v).State (O v)
  | .asleep => .asleep
  | .running s => .running (m.state v s)
  | .completed o => .completed o

def cfg (c : Config G P) : Config G Q :=
  ⟨fun v => stat m v (c.status v), c.transit,c.queue,c.sent,c.consumed⟩

@[simp] private theorem stA (v : G.V) : stat m v .asleep = .asleep := rfl
@[simp] private theorem stR (v : G.V) (s) : stat m v (.running s) = .running (m.state v s) := rfl
@[simp] private theorem stC (v : G.V) (o) : stat m v (.completed o) = .completed o := rfl
private theorem lens (c : Config G P) (v : G.V) : (cfg m c).lens v = c.lens v := rfl
private theorem cfgSt (c : Config G P) (v : G.V) : (cfg m c).status v = stat m v (c.status v) := rfl

private theorem upd (s : ∀ v, Status (P v).State (O v)) (v : G.V) (a : Status (P v).State (O v)) :
    (fun w => stat m w (Function.update s v a w)) = Function.update (fun w => stat m w (s w)) v (stat m v a) := by
  funext w; by_cases eq : w=v
  · subst w; simp only [Function.update_self]
  · simp only [Function.update_of_ne eq]

private theorem enabled (c : Config G P) (v : G.V) : (cfg m c).enabled v = c.enabled v := by
  simp only [Config.enabled,lens,cfgSt]; cases hs : c.status v with
  | asleep | completed => rfl
  | running s => cases hi : (P v).step s <;> simp [←m.instr,hi,Instr.map]

private theorem step (tag : Tag Q) (c : Config G P) (e : Event G) :
    (c.step (fun v s => tag v (m.state v s)) e).map (cfg m) = (cfg m c).step tag e := by
  have quiet : (cfg m c).Quiet ↔ c.Quiet := by simp only [Config.Quiet,enabled]
  cases e <;> simp only [Config.step,quiet,cfgSt,lens]
  case wake v => cases hs : c.status v <;> by_cases hq : c.Quiet <;>
      simp [cfg,hs,hq,upd,m.init]
  case deliver p => cases ht : c.transit p <;> by_cases hq : c.Quiet <;> simp [cfg,hq,ht]
  case op v => cases hs : c.status v with
    | asleep | completed => rfl
    | running s =>
      cases hi : (P v).step s with
      | send | tau | complete => simp [cfg,hs,←m.instr,hi,Instr.map,upd]
      | test gs fl sc => cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl <;> simp [cfg,hs,←m.instr,hi,Instr.map,hf,upd]
        | some a => obtain ⟨n,g,i⟩ := a; cases ht : g.take <;> simp [cfg,hs,←m.instr,hi,Instr.map,hf,upd,ht]

variable {tag : Tag Q} (ρ : Run Q tag)
private def liftState : ℕ → Config G P
  | 0 => Config.init _
  | t+1 => let c := liftState t; match ρ.ev t with
           | none => c
           | some e => (c.step (fun v s => tag v (m.state v s)) e).getD c

private theorem lift_ok (t : ℕ) : cfg m (liftState m ρ t) = ρ.cfg t := by
  induction t with
  | zero => rw [ρ.start]; rfl
  | succ t ih => have h := ρ.next t; cases ev : ρ.ev t with
    | none => rw [ev] at h; simpa [liftState,ev,h.1] using ih
    | some e => rw [ev] at h; have eq := step m tag (liftState m ρ t) e; rw [ih,h] at eq
                cases hs : (liftState m ρ t).step (fun v s => tag v (m.state v s)) e <;> simp_all [liftState]

/-- Lift the scheduler from the forgetful program to the history-carrying one.
The quantities and labels on every channel are identical, not just their totals. -/
def liftRun : Run P (fun v s => tag v (m.state v s)) where
  cfg := liftState m ρ
  ev := ρ.ev
  start := rfl
  next t := by
    have h := ρ.next t; cases ev : ρ.ev t with
    | none => rw [ev] at h; refine ⟨by simp [liftState,ev],?_⟩; intro e
              have eq := step m tag (liftState m ρ t) e; rw [lift_ok,h.2] at eq; simpa using eq
    | some e => rw [ev] at h; have eq := step m tag (liftState m ρ t) e; rw [lift_ok,h] at eq
                cases hs : (liftState m ρ t).step (fun v s => tag v (m.state v s)) e <;> simp_all [liftState]

theorem lift_cfg (t : ℕ) : cfg m ((liftRun m ρ).cfg t) = ρ.cfg t := lift_ok m ρ t

theorem lift_fair (fair : IsFair ρ) : IsFair (liftRun m ρ) := by
  constructor
  · intro v; obtain ⟨t,h⟩ := fair.1 v; refine ⟨t,?_⟩; intro hs; apply h; rw [←lift_cfg m ρ t]; simp [cfg,hs,stat]
  · intro t p h; apply fair.2 t p; rw [←lift_cfg m ρ t]; exact h

theorem observed (c : Config G P) (v : G.V) : (cfg m c).observed v = c.observed v := by
  simp only [Config.observed,cfgSt,lens]; cases hs : c.status v with
  | asleep | completed => rfl
  | running s => cases hi : (P v).step s <;> simp [cfg,←m.instr,hi,Instr.map] <;> rfl

end MachineProjection
end EulerianLE
end

section
namespace EulerianLE.Reassociate
variable {d : ℕ} {X Y Z : Type} (a : NodeProg d X) (b : X → NodeProg d Y) (c : Y → NodeProg d Z)

/-- `A;(B;C)` remembers the output of A even during C, whereas `(A;B);C`
forgets it. This is a projection of machines, not an isomorphism of states. -/
def forget : (a.comp (fun x => (b x).comp c)).State → ((a.comp b).comp c).State
  | .inl s => .inl (.inl s)
  | .inr ⟨x,.inl s⟩ => .inl (.inr ⟨x,s⟩)
  | .inr ⟨_,.inr z⟩ => .inr z

theorem init : forget a b c (a.comp (fun x => (b x).comp c)).init = ((a.comp b).comp c).init := rfl

theorem instr (s : (a.comp (fun x => (b x).comp c)).State) :
    ((a.comp (fun x => (b x).comp c)).step s).map (forget a b c) = ((a.comp b).comp c).step (forget a b c s) := by
  cases s with
  | inl s => cases hi : a.step s <;> simp [NodeProg.comp,forget,Instr.map,hi,Function.comp_def]
             cases ‹Option a.State› <;> rfl
  | inr p => obtain ⟨x,s⟩ := p; cases s with
    | inl s => cases hi : (b x).step s <;> simp [NodeProg.comp,forget,Instr.map,hi,Function.comp_def]
               cases ‹Option (b x).State› <;> rfl
    | inr p => obtain ⟨y,s⟩ := p; cases hi : (c y).step s <;> simp [NodeProg.comp,forget,Instr.map,hi,Function.comp_def]
               cases ‹Option (c y).State› <;> rfl

end EulerianLE.Reassociate
end

section
namespace EulerianLE.RunRetag
variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}

/-- Relabel every queued and in-flight pulse, leaving its FIFO position alone. -/
def relabel (f : Phase → Phase) (c : Config G P) : Config G P :=
  {c with queue := fun p => (c.queue p).map f, transit := fun p => (c.transit p).map f}

private theorem mapUpdate {α : Type} [DecidableEq α] (f : Phase → Phase) (x : α → List Phase) (p : α) (l : List Phase) :
    (fun q => (Function.update x p l q).map f) = Function.update (fun q => (x q).map f) p (l.map f) := by
  funext q; by_cases h : q=p <;> simp [Function.update,h]

private theorem lens (f : Phase → Phase) (c : Config G P) (v : G.V) : (relabel f c).lens v = c.lens v := by
  funext i; simp [Config.lens,relabel]

private theorem quiet (f : Phase → Phase) (c : Config G P) : (relabel f c).Quiet ↔ c.Quiet := by
  have st : (relabel f c).status = c.status := rfl
  simp only [Config.Quiet,Config.enabled,lens,st]

/-- Relabelling commutes with the actual transition, including blocked or illegal events. -/
theorem step (f : Phase → Phase) (c : Config G P) (tag : Tag P) (e : Event G) :
    (c.step tag e).map (relabel f) = (relabel f c).step (fun v s => f (tag v s)) e := by
  have st : (relabel f c).status = c.status := rfl
  have tr (p) : (relabel f c).transit p = (c.transit p).map f := rfl
  cases e <;> simp only [Config.step,quiet,st,tr,lens]
  case deliver p => cases h : c.transit p <;> by_cases hq : c.Quiet <;>
                   simp [Config.step,quiet,hq,relabel,h,mapUpdate,List.map_append]
  case wake v => cases h : c.status v <;> by_cases hq : c.Quiet <;> simp [Config.step,quiet,hq,relabel,h]
  case op v => cases h : c.status v with
    | asleep | completed => simp [Config.step,relabel,h]
    | running s => cases hi : (P v).step s with
      | send | tau | complete => simp [Config.step,relabel,h,hi,mapUpdate]
      | test gs fl sc => cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl <;> simp [Config.step,lens,hf,relabel,h,hi]
        | some a => obtain ⟨n,g,i⟩ := a; cases ht : g.take <;> simp [Config.step,lens,hf,relabel,h,hi,ht,mapUpdate,List.map_tail]

private abbrev erase := @relabel G Out P (fun _ => Phase.first)
variable {tag : Tag P} (ρ : Run P tag) (newTag : Tag P)

def state : ℕ → Config G P
  | 0 => Config.init _
  | t+1 => let c := state t; match ρ.ev t with
           | none => c
           | some e => (c.step newTag e).getD c

private theorem aligned (t : ℕ) : erase (state ρ newTag t) = erase (ρ.cfg t) := by
  induction t with
  | zero => rw [ρ.start]; rfl
  | succ t ih =>
    have legal := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at legal; simpa only [state,he,legal.1] using ih
    | some e =>
      rw [he] at legal
      have same : ((state ρ newTag t).step newTag e).map erase = ((ρ.cfg t).step tag e).map erase := by
        rw [step,step]; exact congrArg (fun c => c.step (stdTag P) e) ih
      rw [legal] at same; cases h : (state ρ newTag t).step newTag e <;> simp_all [state]

/-- Run the same scheduler with a different state-dependent label on every send. -/
def run : Run P newTag where
  cfg := state ρ newTag
  ev := ρ.ev
  start := rfl
  next t := by
    have eq (e : Event G) : ((state ρ newTag t).step newTag e).map erase = ((ρ.cfg t).step tag e).map erase := by
      rw [step,step]; exact congrArg (fun c => c.step (stdTag P) e) (aligned ρ newTag t)
    have legal := ρ.next t; cases he : ρ.ev t with
    | none => rw [he] at legal
              refine ⟨by simp [state,he],?_⟩; intro e; have h := eq e; rw [legal.2] at h; simpa using h
    | some e => rw [he] at legal; have h := eq e; rw [legal] at h
                cases hs : (state ρ newTag t).step newTag e <;> simp_all [state]

theorem status (t : ℕ) : ((run ρ newTag).cfg t).status = (ρ.cfg t).status := by
  have h := congrArg (fun c : Config G P => c.status) (aligned ρ newTag t); exact h

theorem fair (h : IsFair ρ) : IsFair (run ρ newTag) := by
  constructor
  · intro v; obtain ⟨t,ht⟩ := h.1 v; exact ⟨t,by rwa [status]⟩
  · intro t p hp; apply h.2 t p; intro empty; apply hp
    have eq := congrArg (fun c : Config G P => c.transit p) (aligned ρ newTag t)
    change (((run ρ newTag).cfg t).transit p).map _ = ((ρ.cfg t).transit p).map _ at eq
    simpa [empty] using eq

end EulerianLE.RunRetag
end

section
namespace EulerianLE.CompositionClosure
variable {G : Network} {I X Y Z : G.V → Type}
variable (A : Algorithm G.V G.deg I X) (B : Algorithm G.V G.deg X Y) (C : Algorithm G.V G.deg Y Z) (x : ∀ v, I v)

def forget : MachineProjection.Map ((A.comp (B.comp C)).progs x) (((A.comp B).comp C).progs x) where
  state v := Reassociate.forget (A v (x v)) (B v) (C v)
  init v := rfl
  instr v := Reassociate.instr (A v (x v)) (B v) (C v)

variable (ρ : Run (((A.comp B).comp C).progs x) (compTag (A.comp B) C x))

/-- Same events, same observed labels as the supplied run; the extra state is
only the retained intermediate output on the C branch. -/
abbrev withHistory := MachineProjection.liftRun (forget A B C x) ρ

/-- Same events and local program states, now tagged to test A's isolation. -/
abbrev atA := RunRetag.run (withHistory A B C x ρ) (compTag A (B.comp C) x)

theorem atA_fair (h : IsFair ρ) : IsFair (atA A B C x ρ) :=
  RunRetag.fair _ _ (MachineProjection.lift_fair _ _ h)

theorem originalObserved (t : ℕ) (v : G.V) : (ρ.cfg t).observed v = ((withHistory A B C x ρ).cfg t).observed v := by
  rw [←MachineProjection.lift_cfg (forget A B C x) ρ t]; apply MachineProjection.observed

theorem atA_status (t : ℕ) : ((atA A B C x ρ).cfg t).status = ((withHistory A B C x ρ).cfg t).status := RunRetag.status _ _ t

end EulerianLE.CompositionClosure
end

section
/-! Compress a projected execution whose deleted events leave its state unchanged.
This module concerns the change of clock only. The caller must prove that a tail
without retained events has no enabled standalone event. -/
namespace PulseProjection

private theorem leastWitness {p : Nat → Prop} {m : Nat} (hm : p m) :
    ∃ j, p j ∧ ∀ k, k < j → ¬ p k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ k, k < m ∧ p k
    · obtain ⟨k, hkm, hk⟩ := h
      exact ih k hkm hk
    · exact ⟨m, hm, fun k hk hp => h ⟨k, hk, hp⟩⟩

variable {E S : Type} (event : Nat → Option E)

private structure EndOfBlock (t j : Nat) : Prop where
  le : t ≤ j
  gap : ∀ k, t ≤ k → k < j → event k = none
  exhausted : event j = none → ∀ k, t ≤ k → event k = none

private theorem hasEnd (t : Nat) : ∃ j, EndOfBlock event t j := by
  by_cases h : ∃ k, t ≤ k ∧ event k ≠ none
  · obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj, hmin⟩ := leastWitness (p := fun k => t ≤ k ∧ event k ≠ none) hk
    exact ⟨j, hj.1, fun k ht hkj => Classical.byContradiction fun hp => hmin k hkj ⟨ht,hp⟩,
      fun hj' => False.elim (hj.2 hj')⟩
  · exact ⟨t, Nat.le_refl _, fun _ h₁ h₂ => by omega,
      fun _ k ht => Classical.byContradiction fun hp => h ⟨k, ht, hp⟩⟩

/-- Last old-clock time in this block. When no event remains, blocks are singletons. -/
noncomputable def last (t : Nat) : Nat := Classical.choose (hasEnd event t)

private theorem block (t : Nat) : EndOfBlock event t (last event t) :=
  Classical.choose_spec (hasEnd event t)

/-- Old-clock time at the start of new-clock step `n`. -/
noncomputable def start : Nat → Nat
  | 0 => 0
  | n+1 => last event (start n) + 1

noncomputable def kept (n : Nat) := event (last event (start event n))

theorem start_lt (n : Nat) : start event n < start event (n+1) := by
  exact Nat.lt_succ_of_le (block event (start event n)).le

/-- Every old-clock time after `start n` belongs to a block at or after `n`. -/
theorem cover {n t : Nat} (ht : start event n ≤ t) :
    ∃ i, n ≤ i ∧ start event i ≤ t ∧ t < start event (i+1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => exact ⟨n, Nat.le_refl _, by omega, by simpa using start_lt event n⟩
  | succ d ih =>
    obtain ⟨i, hi, hl, hu⟩ := ih (by omega)
    by_cases hh : start event (i+1) = start event n + (d+1)
    · exact ⟨i+1, by omega, by omega, by rw [← hh]; exact start_lt event _⟩
    · exact ⟨i, hi, by omega, by omega⟩

variable (state : Nat → S) (silent : ∀ t, event t = none → state (t+1) = state t)

include silent in
theorem inBlock {i t : Nat} (hl : start event i ≤ t) (hu : t < start event (i+1)) :
    state t = state (start event i) := by
  change t < last event (start event i) + 1 at hu
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, silent _ ((block event (start event i)).gap _ (by omega) (by omega))]
    exact ih (by omega) (by omega)

include silent in
/-- The compressed stream obeys the standalone step rule, including its strict
terminal stutter rule. The last hypothesis is needed only on a wholly silent tail. -/
theorem runNext (step : S → E → Option S)
    (valid : ∀ t e, event t = some e → step (state t) e = some (state (t+1)))
    (terminal : ∀ t, (∀ k, t ≤ k → event k = none) → ∀ e, step (state t) e = none)
    (n : Nat) :
    match kept event n with
    | some e => step (state (start event n)) e = some (state (start event (n+1)))
    | none => state (start event (n+1)) = state (start event n) ∧
        ∀ e, step (state (start event n)) e = none := by
  let t := start event n
  let j := last event t
  have hq : state j = state t := inBlock event state silent (block event t).le (Nat.lt_succ_self _)
  change (match event j with
    | some e => step (state t) e = some (state (j+1))
    | none => state (j+1) = state t ∧ ∀ e, step (state t) e = none)
  cases hj : event j with
  | some e => exact hq ▸ valid j e hj
  | none => exact ⟨(silent j hj).trans hq, terminal t ((block event t).exhausted hj)⟩

include silent in
/-- In particular every wake-up already witnessed by an old-clock state is still witnessed. -/
theorem visits (P : S → Prop) (h : ∃ t, P (state t)) : ∃ i, P (state (start event i)) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨i, _, hl, hu⟩ := cover event (n := 0) (t := t) (Nat.zero_le _)
  exact ⟨i, inBlock event state silent hl hu ▸ ht⟩

/-- A pending-pulse obligation discharged by a retained delivery stays fair in the new clock. -/
theorem responds (P : S → Prop) (e : E)
    (h : ∀ t, P (state t) → ∃ k, t ≤ k ∧ event k = some e)
    (n : Nat) (hp : P (state (start event n))) : ∃ i, n ≤ i ∧ kept event i = some e := by
  obtain ⟨k, hk, he⟩ := h _ hp
  obtain ⟨i, hi, hl, hu⟩ := cover event hk
  change k < last event (start event i) + 1 at hu
  have eq : k = last event (start event i) := by
    apply Classical.byContradiction
    intro ne
    have hn := (block event (start event i)).gap k hl (by omega)
    rw [he] at hn
    contradiction
  exact ⟨i, hi, by simpa only [kept, ← eq] using he⟩

end PulseProjection
end

section
namespace EulerianLE.RetagStream
variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable (E : ℕ → Option (Event G)) (b : ℕ → Config G P) (newTag : Tag P)

/-- Replay a stream before compressing the clock: `none` is deletion of one
other-phase event, not a claim that the standalone machine is terminal. -/
def state : ℕ → Config G P
  | 0 => Config.init _
  | t+1 => let c := state t; match E t with
           | some e => (c.step newTag e).getD c
           | none => c

private abbrev erase := @RunRetag.relabel G Out P (fun _ => Phase.first)

structure Valid (tag : Tag P) : Prop where
  start : b 0 = Config.init _
  move : ∀ t e, E t = some e → (b t).step tag e = some (b (t+1))
  still : ∀ t, E t = none → b (t+1) = b t

variable {tag : Tag P} (ok : Valid E b tag)
include ok in
theorem aligned (t : ℕ) : erase (state E newTag t) = erase (b t) := by
  induction t with
  | zero => rw [ok.start]; rfl
  | succ t ih => cases h : E t with
    | none => simpa only [state,h,ok.still t h] using ih
    | some e =>
      have eq : ((state E newTag t).step newTag e).map erase = ((b t).step tag e).map erase := by
        rw [RunRetag.step,RunRetag.step]; exact congrArg (fun c => c.step (stdTag P) e) ih
      rw [ok.move t e h] at eq; cases hs : (state E newTag t).step newTag e <;> simp_all [state]

include ok in
theorem move (t : ℕ) (e : Event G) (h : E t = some e) : (state E newTag t).step newTag e = some (state E newTag (t+1)) := by
  have eq : ((state E newTag t).step newTag e).map erase = ((b t).step tag e).map erase := by
    rw [RunRetag.step,RunRetag.step]; exact congrArg (fun c => c.step (stdTag P) e) (aligned E b newTag ok t)
  rw [ok.move t e h] at eq; cases hs : (state E newTag t).step newTag e <;> simp_all [state]

/-- Relabelling on the long clock and then deleting the gaps yields exactly
the relabelled configurations of the compressed run. -/
theorem compressed (β : Run P tag) (hev : β.ev = PulseProjection.kept E) (t : ℕ) :
    state E newTag (PulseProjection.start E t) = (RunRetag.run β newTag).cfg t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    let j := PulseProjection.last E (PulseProjection.start E n)
    have low : PulseProjection.start E n ≤ j := by have h := PulseProjection.start_lt E n; change _ < j+1 at h; omega
    have align : state E newTag j = (RunRetag.run β newTag).cfg n :=
      (PulseProjection.inBlock E _ (fun t h => by simp [state,h]) low (Nat.lt_succ_self _)).trans ih
    change (state E newTag (j+1)) = (RunRetag.state β newTag (n+1))
    have he : β.ev n = E j := by rw [hev]; rfl
    simp only [state,RunRetag.state,he]; change state E newTag j = RunRetag.state β newTag n at align
    rw [align]; cases E j <;> rfl

end EulerianLE.RetagStream
end

section
namespace PulseProjection

/-- If the first `s` sends carried `a`, the FIFO observation ending at absolute
position `used.length + k ≤ s` contains only `a`. `flight` has not arrived yet. -/
theorem fifoPrefix {α : Type} (a : α) (used waiting flight later : List α) (s k : Nat)
    (ledger : used ++ waiting ++ flight = List.replicate s a ++ later)
    (cap : used.length + k ≤ s) : ∀ x ∈ waiting.take k, x = a := by
  induction used generalizing s with
  | cons b bs ih =>
    cases s with
    | zero => simp at cap
    | succ s =>
      simp only [List.cons_append, List.replicate_succ, List.cons.injEq] at ledger
      exact ih s ledger.2 (by simp only [List.length_cons] at cap; omega)
  | nil =>
    simp only [List.nil_append] at ledger
    simp only [List.length_nil, Nat.zero_add] at cap
    induction k generalizing s waiting with
    | zero => simp
    | succ k ih =>
      cases waiting with
      | nil => simp
      | cons b bs =>
        cases s with
        | zero => omega
        | succ s =>
          simp only [List.cons_append, List.replicate_succ, List.cons.injEq] at ledger
          intro x hx
          rcases List.mem_cons.mp hx with h | h
          · exact h.trans ledger.1
          · exact ih bs s ledger.2 (by omega) x h

/-- At a test by a node still running A, after its peer has switched to B,
the peer's receives were all supplied by this node's sends. The peer exhausted
its port budget. Thus even a non-consuming peek fits inside the peer's A prefix. -/
theorem testAfterPeerSwitch {α : Type} (a : α) (used waiting flight later : List α)
    {ours sentByPeer takenByPeer d k : Nat}
    (ledger : used ++ waiting ++ flight = List.replicate sentByPeer a ++ later)
    (spent : sentByPeer + takenByPeer = d) (supplied : takenByPeer ≤ ours)
    (postTest : ours + (used.length + k) ≤ d) : ∀ x ∈ waiting.take k, x = a :=
  fifoPrefix a used waiting flight later sentByPeer k ledger (by omega)

/-- Deleting candidates from a prioritized search does not change the winner
if the winner survives. Used for port choice inside a guard; failed guards also
remain failed when every queue shrinks. -/
theorem findAfterThinning {α : Type} (xs : List α) (full thin : α → Bool)
    (shrinks : ∀ x, thin x = true → full x = true)
    (survives : ∀ x, xs.find? full = some x → thin x = true) :
    xs.find? thin = xs.find? full := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hf : full x with
    | true =>
      have ht := survives x (by simp [hf])
      simp [hf, ht]
    | false =>
      have ht : thin x = false := by cases hh : thin x <;> simp_all
      simp only [List.find?_cons, hf, ht] at survives ⊢
      exact ih survives

end PulseProjection
end

section
namespace EulerianLE
namespace PulseAccounting

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

theorem firedLength {deg : Nat} {q : Fin deg → Nat} {gs : List (Guard deg)}
    {k n g i} (h : fireFrom q gs k = some (n,g,i)) : max g.need 1 ≤ q i := by
  induction gs generalizing k with
  | nil => simp [fireFrom] at h
  | cons a gs ih =>
    cases hs : a.select q with
    | none => exact ih (by simpa [fireFrom, hs] using h)
    | some j =>
      simp [fireFrom, hs] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      have hp := List.find?_some hs
      simp at hp
      exact max_le hp.2.1 hp.2.2

private def Ledger (c : Config G P) : Prop := ∀ p : G.Port,
  c.consumed p + (c.queue p).length + (c.transit p).length = c.sent (G.link p)

private theorem stepLedger (e : Event G) (h : c.step tag e = some z) (bal : Ledger c) : Ledger z := by
  cases e with
  | wake v =>
    unfold Config.step at h; repeat' split at h
    all_goals first | contradiction | (cases h; exact bal)
  | deliver p =>
    cases ht : c.transit p with
    | nil => simp [Config.step, ht] at h
    | cons a tl =>
      by_cases quiet : c.Quiet
      · simp [Config.step, ht, quiet] at h; subst z
        intro q; by_cases eq : q = p
        · subst q; have hb := bal p; simp [ht] at hb
          simp [Function.update]; omega
        · simpa [Function.update, eq] using bal q
      · simp [Config.step, ht, quiet] at h
  | op v =>
    cases hs : c.status v with
    | asleep | completed => simp [Config.step, hs] at h
    | running s =>
      cases hi : (P v).step s with
      | send i n =>
        simp [Config.step, hs, hi] at h; subst z
        intro p
        by_cases hp : p = G.link ⟨v,i⟩
        · subst p
          have hb := bal (G.link ⟨v,i⟩)
          rw [G.link_involutive] at hb
          simp only [G.link_involutive ⟨v,i⟩, Function.update_self, List.length_append, List.length_singleton]; omega
        · have hq : G.link p ≠ ⟨v,i⟩ := by
            intro he; exact hp ((G.link_involutive p).symm.trans (congrArg G.link he))
          simpa [Function.update, hp, hq] using bal p
      | tau | complete => simp [Config.step, hs, hi] at h; subst z; exact bal
      | test gs fl sc =>
        cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl <;> simp [Config.step, hs, hi, hf] at h; subst z; exact bal
        | some triple =>
          obtain ⟨n,g,i⟩ := triple
          cases hg : g.take with
          | false => simp [Config.step, hs, hi, hf, hg] at h; subst z; exact bal
          | true =>
            simp [Config.step, hs, hi, hf, hg] at h; subst z
            intro q; by_cases eq : q = ⟨v,i⟩
            · subst q
              have hk := firedLength hf
              simp only [Config.lens] at hk
              have hb := bal ⟨v,i⟩
              simp [Function.update]; omega
            · simpa [Function.update, eq] using bal q

/-- The exact per-port conservation identity, at arbitrary times and under
arbitrary tags. No fairness, termination or graph simplicity is needed. -/
theorem ledger (ρ : Run P tag) (t : Nat) (p : G.Port) :
    (ρ.cfg t).consumed p + ((ρ.cfg t).queue p).length + ((ρ.cfg t).transit p).length =
      (ρ.cfg t).sent (G.link p) := by
  suffices Ledger (ρ.cfg t) from this p
  induction t with
  | zero => rw [ρ.start]; simp [Ledger, Config.init]
  | succ t ih =>
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1]; exact ih
    | some e => rw [he] at h; exact stepLedger e h ih

section Local
variable {deg : Nat} {O : Type} {Q : NodeProg deg O} {a b : LConfig Q} {o : O}

private theorem donePersists (hs : a.status = .completed o)
    (step : LStep Q a b) : b.status = .completed o := by
  cases step with
  | wake h => rw [hs] at h; contradiction
  | deliver => exact hs
  | op _ h => simp [LConfig.opStep, hs] at h

/-- At the handoff the local port budget is spent, even though arbitrary
further arrivals to this completed node are still legal local steps. -/
theorem spentOnExit {d : Nat} (cond : LocalCond2 Q d) (reach : LReach Q a)
    (hs : a.status = .completed o) (i : Fin deg) : a.sent i + a.consumed i = d := by
  apply (cond a reach i).mp
  intro b path z op
  have hd : b.status = .completed o := by
    clear op
    induction path with
    | refl => exact hs
    | tail _ step ih => exact donePersists ih step
  simp [LConfig.opStep, hd] at op

end Local
end PulseAccounting
end EulerianLE
end

section
namespace EulerianLE
namespace GuardReplay

variable {deg : Nat} {full thin : Fin deg → Nat}

private theorem selectSame (g : Guard deg) (shrink : ∀ i, thin i ≤ full i)
    (ok : ∀ i, g.select full = some i → max g.need 1 ≤ thin i) :
    g.select thin = g.select full := by
  apply PulseProjection.findAfterThinning
  · intro i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, h.2.trans (shrink i)⟩
  · intro i h
    have hmem := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem ⊢
    exact ⟨hmem.1, ok i h⟩

theorem fireSame (gs : List (Guard deg)) (k : Nat) (shrink : ∀ i, thin i ≤ full i)
    (ok : ∀ n g i, fireFrom full gs k = some (n,g,i) → max g.need 1 ≤ thin i) :
    fireFrom thin gs k = fireFrom full gs k := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    cases hs : g.select full with
    | some i =>
      have ht := selectSame g shrink (fun j hj => ok k g j (by simp [fireFrom, hj]))
      simp [fireFrom, ht, hs]
    | none =>
      have ht := selectSame g shrink (by simp [hs])
      simp only [fireFrom, ht, hs]
      exact ih (k+1) (fun n g' i h => ok n g' i (by simpa [fireFrom, hs] using h))

private theorem filterLength (q : List Phase) (k : Nat) (hlen : k ≤ q.length)
    (pure : Phase.second ∉ q.take k) : k ≤ (q.filter (· == Phase.first)).length := by
  induction k generalizing q with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases q with
    | nil => simp at hlen
    | cons a q =>
      cases a with
      | first =>
        simp at pure hlen ⊢
        exact ih q hlen pure
      | second => simp at pure

/-- Delete B pulses from *every* queue. A test still takes the same branch and
port if the observed prefix of its winning queue was pure; no purity is required
at unselected ports, or when every guard failed. -/
theorem replay (queue : Fin deg → List Phase) (gs : List (Guard deg)) (k : Nat)
    (pure : ∀ n g i, fireFrom (fun i => (queue i).length) gs k = some (n,g,i) →
      Phase.second ∉ (queue i).take (max g.need 1)) :
    fireFrom (fun i => ((queue i).filter (· == Phase.first)).length) gs k =
      fireFrom (fun i => (queue i).length) gs k := by
  apply fireSame gs k (fun i => List.length_filter_le ..)
  intro n g i h
  exact filterLength _ _ (PulseAccounting.firedLength h) (pure n g i h)

end GuardReplay
end EulerianLE
end

section
namespace EulerianLE
namespace SchedulerGate

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

private def site : Event G → G.V
  | .wake v | .op v => v
  | .deliver p => p.1

theorem opPossible (v : G.V) :
    (c.step tag (.op v)).isSome = c.enabled v := by
  cases hs : c.status v with
  | asleep | completed => simp [Config.step, Config.enabled, hs]
  | running s =>
    cases hi : (P v).step s with
    | send | tau | complete => simp [Config.step, Config.enabled, hs, hi]
    | test gs fl sc =>
      cases hf : fireFrom (c.lens v) gs 0 with
      | none => cases fl <;> simp [Config.step, Config.enabled, hs, hi, hf]
      | some triple =>
        obtain ⟨n,g,i⟩ := triple
        cases ht : g.take <;> simp [Config.step, Config.enabled, hs, hi, hf, ht]

private theorem enabled_congr (u : G.V) (hs : z.status u = c.status u)
    (hq : ∀ i, z.queue ⟨u,i⟩ = c.queue ⟨u,i⟩) : z.enabled u = c.enabled u := by
  have hl : z.lens u = c.lens u := funext fun i => congrArg List.length (hq i)
  simp only [Config.enabled, hs, hl]

private theorem port_ne {u : G.V} {p : G.Port} (h : u ≠ p.1) (i : Fin (G.deg u)) :
    (⟨u,i⟩ : G.Port) ≠ p := fun eq => h (congrArg Sigma.fst eq)

/-- Sending changes remote transit, not the receiving node's enabledness. Only
wake and delivery may break quiet, and each can enable at most its own site. -/
private theorem unchanged (e : Event G) (h : c.step tag e = some z) (u : G.V)
    (hn : u ≠ site e) : z.enabled u = c.enabled u := by
  cases e <;> simp only [site] at hn <;> simp only [Config.step] at h <;> repeat' split at h
  all_goals first | contradiction | (
    cases h
    apply enabled_congr
    · first | rfl | exact Function.update_of_ne hn _ _
    · intro i
      first | rfl | exact Function.update_of_ne (port_ne hn i) _ _)

private theorem wake_quiet (v : G.V) (h : c.step tag (.wake v) = some z) : c.Quiet := by
  by_contra nq
  cases hs : c.status v <;> simp [Config.step, hs, nq] at h

private theorem deliver_quiet (p : G.Port) (h : c.step tag (.deliver p) = some z) : c.Quiet := by
  by_contra nq
  cases ht : c.transit p <;> simp [Config.step, ht, nq] at h

private def Exclusive (c : Config G P) := ∀ u v, c.enabled u = true → c.enabled v = true → u = v

private theorem active_before (e : Event G) (step : c.step tag e = some z) (one : Exclusive c)
    (u : G.V) (hu : c.enabled u = true) : e = .op u := by
  cases e with
  | wake v => simp [wake_quiet v step u] at hu
  | deliver p => simp [deliver_quiet p step u] at hu
  | op v =>
    have hv : c.enabled v = true := by rw [← opPossible (tag := tag), step]; rfl
    rw [one v u hv hu]

private theorem exclusive_step (e : Event G) (h : c.step tag e = some z) (one : Exclusive c) :
    Exclusive z := by
  have onlySite (u : G.V) (hu : z.enabled u = true) : u = site e := by
    by_contra ne
    rw [unchanged e h u ne] at hu
    have eq := active_before e h one u hu
    exact ne (by rw [eq]; rfl)
  exact fun u v hu hv => (onlySite u hu).trans (onlySite v hv).symm

/-- At every time of every mission run, fair or not, at most one node can act. -/
theorem uniqueEnabled (ρ : Run P tag) (t : Nat) :
    ∀ u v, (ρ.cfg t).enabled u = true → (ρ.cfg t).enabled v = true → u = v := by
  change Exclusive (ρ.cfg t)
  induction t with
  | zero => rw [ρ.start]; simp [Exclusive, Config.init, Config.enabled]
  | succ t ih =>
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1]; exact ih
    | some e => rw [he] at h; exact exclusive_step e h ih

/-- In particular, an A operation that is enabled in the composed run cannot be
starved by B activity. This follows from legality, without instruction fairness. -/
theorem nextOp (ρ : Run P tag) (t : Nat) (v : G.V) (hv : (ρ.cfg t).enabled v = true) :
    ρ.ev t = some (.op v) := by
  have h := ρ.next t
  cases he : ρ.ev t with
  | none =>
    rw [he] at h
    rw [← opPossible (tag := tag), h.2 (.op v)] at hv
    contradiction
  | some e =>
    rw [he] at h
    rw [active_before e h (uniqueEnabled ρ t) v hv]

end SchedulerGate
end EulerianLE
end

section
namespace EulerianLE
variable {G : Network} {In O Z : G.V → Type} {A : Algorithm G.V G.deg In O} {B : Algorithm G.V G.deg O Z} {x : ∀ v, In v}

/-- The A projection needs purity of observations, not a uniform port budget. -/
def PureA (ρ : Run ((A.comp B).progs x) (compTag A B x)) := ∀ t v s,
  (ρ.cfg t).status v = .running (.inl s) → Phase.second ∉ (ρ.cfg t).observed v

private theorem enabledIfObserved {U : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (U v)} (c : Config G P) (v : G.V) (phase : Phase)
    (seen : phase ∈ c.observed v) : c.enabled v = true := by
  unfold Config.observed at seen; unfold Config.enabled; repeat' split at *
  all_goals simp_all

theorem PureA.ofComposable {I : Set (∀ v, In v)} (comp : IsComposable A I) (hx : x ∈ I)
    (ρ : Run ((A.comp B).progs x) (compTag A B x)) (fair : IsFair ρ) : PureA ρ := by
  intro t v s hs observed
  have op := SchedulerGate.nextOp ρ t v (enabledIfObserved _ _ _ observed)
  exact (comp.2 _ B x hx ρ fair t v op).2 s hs observed

theorem PureA.sameTest {ρ : Run ((A.comp B).progs x) (compTag A B x)} (h : PureA ρ) (t : ℕ) (v : G.V) {s : (A v (x v)).State}
    (hs : (ρ.cfg t).status v = .running (.inl s)) {gs fl sc} (hi : (A v (x v)).step s = .test gs fl sc) :
    fireFrom (fun i => (((ρ.cfg t).queue ⟨v,i⟩).filter (· == Phase.first)).length) gs 0 = fireFrom ((ρ.cfg t).lens v) gs 0 := by
  apply GuardReplay.replay (fun i => (ρ.cfg t).queue ⟨v,i⟩); intro n g i hf
  change fireFrom ((ρ.cfg t).lens v) gs 0 = some (n,g,i) at hf
  simpa only [Config.observed,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] using h t v s hs

def PureB (ρ : Run ((A.comp B).progs x) (compTag A B x)) := ∀ t v s,
  (ρ.cfg t).status v = .running (.inr s) → Phase.first ∉ (ρ.cfg t).observed v

theorem PureB.ofComposable {I : Set (∀ v, In v)} (comp : IsComposable A I) (hx : x ∈ I)
    (ρ : Run ((A.comp B).progs x) (compTag A B x)) (fair : IsFair ρ) : PureB ρ := by
  intro t v s hs observed
  have op := SchedulerGate.nextOp ρ t v (enabledIfObserved _ _ _ observed)
  exact (comp.2 _ B x hx ρ fair t v op).1 s hs observed

end EulerianLE
end

section
namespace EulerianLE
namespace LocalHistory

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

/-- Status, queue lengths and physical counters use the global configuration.
Only the high-water mark of observed positions needs an additional witness. -/
def view (c : Config G P) (v : G.V) (obs : Fin (G.deg v) → Nat) : LConfig (P v) :=
  ⟨c.status v, c.lens v, fun i => c.sent ⟨v,i⟩, fun i => c.consumed ⟨v,i⟩, obs⟩

private theorem lensFun (c : Config G P) (v : G.V) :
    c.lens v = fun i => (c.queue ⟨v,i⟩).length := rfl

private theorem viewEnabled (c : Config G P) (v : G.V) (obs) :
    (view c v obs).enabled = c.enabled v := by
  cases hs : c.status v with
  | asleep | completed => simp [Config.enabled, LConfig.enabled, view, hs]
  | running s => cases hi : (P v).step s <;> simp [Config.enabled, LConfig.enabled, view, hs, hi]

private theorem updateAt {α : Type} (f : G.Port → α) (v : G.V) (i : Fin (G.deg v)) (x : α) :
    (fun j => Function.update f ⟨v,i⟩ x ⟨v,j⟩) = Function.update (fun j => f ⟨v,j⟩) i x := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem lensAt (f : G.Port → List Phase) (v : G.V) (i : Fin (G.deg v)) (q : List Phase) :
    (fun j => (Function.update f ⟨v,i⟩ q ⟨v,j⟩).length) =
      Function.update (fun j => (f ⟨v,j⟩).length) i q.length := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem port_ne {u : G.V} {p : G.Port} (h : u ≠ p.1) (i : Fin (G.deg u)) :
    (⟨u,i⟩ : G.Port) ≠ p := fun eq => h (congrArg Sigma.fst eq)

def site : Event G → G.V
  | .wake v | .op v => v
  | .deliver p => p.1

theorem away (e : Event G) (h : c.step tag e = some z) (v : G.V)
    (hne : v ≠ site e) (obs) : view z v obs = view c v obs := by
  have neq (p : G.Port) (hp : v ≠ p.1) (i : Fin (G.deg v)) := port_ne hp i
  cases e <;> simp only [site] at hne <;> simp only [Config.step] at h <;> repeat' split at h
  all_goals first | contradiction | (cases h; simp +contextual [view, lensFun, hne, neq])

private theorem localStep (e : Event G) (h : c.step tag e = some z) (v : G.V) (obs)
    (hr : LReach (P v) (view c v obs)) : ∃ obs', LReach (P v) (view z v obs') := by
  by_cases hv : v = site e
  · subst v
    cases e with
    | wake v =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; exact ⟨obs, by simpa [LReach, view, site, lensFun] using hr.tail (LStep.wake _ (by change c.status v = .asleep; assumption))⟩)
    | deliver p =>
      obtain ⟨v,i⟩ := p
      cases ht : c.transit ⟨v,i⟩ with
      | nil => simp [Config.step, ht] at h
      | cons a tl =>
        by_cases hq : c.Quiet
        · simp [Config.step, ht, hq] at h; subst z
          have hdis : (view c v obs).enabled = false := (viewEnabled c v obs).trans (hq v)
          exact ⟨obs, by simpa [LReach, view, site, lensFun, lensAt] using hr.tail (LStep.deliver _ i hdis)⟩
        · simp [Config.step, ht, hq] at h
    | op v =>
      change LReach (P v) (view c v obs) at hr
      change ∃ a, LReach (P v) (view z v a)
      cases hs : c.status v with
      | asleep | completed => simp [Config.step, hs] at h
      | running s =>
        cases hi : (P v).step s with
        | send | tau | complete =>
          simp [Config.step, hs, hi] at h; subst z
          refine ⟨obs, hr.tail (.op _ _ ?_)⟩
          simp [LConfig.opStep, view, hs, hi, lensFun, updateAt]
        | test gs fl sc =>
          cases hf : fireFrom (c.lens v) gs 0 with
          | none =>
            cases fl <;> simp [Config.step, hs, hi, hf] at h; subst z
            refine ⟨obs, hr.tail (.op _ _ ?_)⟩
            simp [LConfig.opStep, view, hs, hi, hf, lensFun] at *
          | some triple =>
            obtain ⟨n,g,i⟩ := triple
            cases ht : g.take <;> simp [Config.step, hs, hi, hf, ht] at h <;> subst z
            all_goals
              refine ⟨Function.update obs i (max (obs i) (c.consumed ⟨v,i⟩ + max g.need 1)), hr.tail (.op _ _ ?_)⟩
              simp [LConfig.opStep, view, hs, hi, hf, ht, lensFun, lensAt, updateAt] at *
  · exact ⟨obs, by rwa [away e h v hv obs]⟩

/-- Every node sees a legal local history, also before its wake and after it
completes. This is what permits using conditions quantified over `LReach`. -/
theorem reachable (ρ : Run P tag) (t : Nat) (v : G.V) :
    ∃ obs, LReach (P v) (view (ρ.cfg t) v obs) := by
  induction t with
  | zero => rw [ρ.start]; exact ⟨fun _ => 0, Relation.ReflTransGen.refl⟩
  | succ t ih =>
    obtain ⟨obs, hr⟩ := ih
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1]; exact ⟨obs,hr⟩
    | some e => rw [he] at h; exact localStep e h v obs hr

end LocalHistory
end EulerianLE
end

section
namespace EulerianLE
namespace FairFIFO

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tag : Tag P}
variable {c z : Config G P}

private theorem prefixStep (e : Event G) (h : c.step tag e = some z) (p : G.Port) (hne : e ≠ .deliver p) :
    c.transit p <+: z.transit p := by
  cases e with
  | wake v =>
    simp only [Config.step] at h; repeat' split at h
    all_goals first | contradiction | (cases h; exact List.prefix_refl _)
  | deliver q =>
    have ne : p ≠ q := fun he => hne (he ▸ rfl)
    simp only [Config.step] at h; repeat' split at h
    all_goals first | contradiction | (cases h; simp [Function.update, ne])
  | op v =>
    simp only [Config.step] at h; repeat' split at h
    all_goals first | contradiction | (cases h; exact List.prefix_refl _) | (cases h; dsimp only; simp only [Function.update_apply]; split <;> simp_all)

private theorem firstDelivery (ρ : Run P tag) (fair : IsFair ρ) (t : Nat) (p : G.Port)
    (nonempty : (ρ.cfg t).transit p ≠ []) : ∃ u, t ≤ u ∧ ρ.ev u = some (.deliver p) ∧
      (ρ.cfg t).transit p <+: (ρ.cfg u).transit p := by
  classical
  let next := Nat.find (fair.2 t p nonempty)
  have spec : t ≤ next ∧ ρ.ev next = some (.deliver p) := Nat.find_spec (fair.2 t p nonempty)
  refine ⟨next,spec.1,spec.2,?_⟩
  suffices ∀ k, t ≤ k → k ≤ next → (ρ.cfg t).transit p <+: (ρ.cfg k).transit p from this next spec.1 le_rfl
  intro k htk
  induction k,htk using Nat.le_induction with
  | base => exact fun _ => List.prefix_refl _
  | succ k htk ih =>
    intro hkn
    have h := ρ.next k
    cases he : ρ.ev k with
    | none => rw [he] at h; rw [h.1]; exact ih (by omega)
    | some e =>
      rw [he] at h
      apply (ih (by omega)).trans (prefixStep e h p ?_)
      intro eq; exact Nat.find_min (fair.2 t p nonempty) (show k < next by omega) ⟨htk,eq ▸ he⟩

/-- The scheduler only promises a delivery *at the port*. FIFO upgrades that
promise to eventual delivery of this occurrence, however far back it is. -/
theorem taggedDelivery (ρ : Run P tag) (fair : IsFair ρ) (t : Nat) (p : G.Port) (a : Phase)
    (mem : a ∈ (ρ.cfg t).transit p) : ∃ u, t ≤ u ∧ ρ.ev u = some (.deliver p) ∧
      ∃ rest, (ρ.cfg u).transit p = a :: rest := by
  obtain ⟨before,after,eq⟩ := List.append_of_mem mem
  clear mem
  induction before generalizing t after with
  | nil =>
    obtain ⟨u,hu,he,suffix,hs⟩ := firstDelivery ρ fair t p (by simp [eq])
    exact ⟨u,hu,he,after ++ suffix, by simpa [eq] using hs.symm⟩
  | cons b bs ih =>
    obtain ⟨u,hu,he,suffix,hs⟩ := firstDelivery ρ fair t p (by simp [eq])
    have ht : (ρ.cfg u).transit p = b :: (bs ++ a :: (after ++ suffix)) := by simpa [eq,List.append_assoc] using hs.symm
    have h := ρ.next u; rw [he] at h
    by_cases hq : (ρ.cfg u).Quiet
    · simp [Config.step, ht, hq] at h
      have hn : (ρ.cfg (u+1)).transit p = bs ++ a :: (after ++ suffix) := by rw [← h]; simp
      obtain ⟨k,hk,ke,tail'⟩ := ih (u+1) (after ++ suffix) hn
      exact ⟨k,by omega,ke,tail'⟩
    · simp [Config.step, ht, hq] at h

theorem asleepStep (e : Event G) (h : c.step tag e = some z) (v : G.V) :
    z.status v = .asleep ↔ c.status v = .asleep ∧ e ≠ .wake v := by
  by_cases hv : v = LocalHistory.site e
  · subst v; cases e with
    | deliver p =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; simp)
    | wake v =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; simp [LocalHistory.site, Function.update])
    | op v =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; simp_all [LocalHistory.site, Function.update])
  · have eq := congrArg LConfig.status (LocalHistory.away e h v hv fun _ => 0)
    change z.status v = c.status v at eq
    have ne : e ≠ .wake v := fun he => hv (by rw [he]; rfl)
    simp [eq,ne]

theorem asleepIff (ρ : Run P tag) (t : Nat) (v : G.V) :
    (ρ.cfg t).status v = .asleep ↔ ∀ k < t, ρ.ev k ≠ some (.wake v) := by
  induction t with
  | zero => simp [ρ.start,Config.init]
  | succ t ih =>
    have heq : (∀ k < t+1, ρ.ev k ≠ some (.wake v)) ↔ (∀ k < t, ρ.ev k ≠ some (.wake v)) ∧ ρ.ev t ≠ some (.wake v) := by
      constructor
      · exact fun h => ⟨fun k hk => h k (by omega),h t (by omega)⟩
      · rintro ⟨h,h'⟩ k hk; rcases lt_or_eq_of_le (show k ≤ t by omega) with lt|rfl; exact h _ lt; exact h'
    rw [heq, ← ih]
    have h := ρ.next t; cases he : ρ.ev t with
    | none => rw [he] at h; simp [h.1]
    | some e => rw [he] at h; simpa using asleepStep e h v

theorem futureWake (ρ : Run P tag) (fair : IsFair ρ) {t : Nat} {v : G.V} (asleep : (ρ.cfg t).status v = .asleep) :
    ∃ k, t ≤ k ∧ ρ.ev k = some (.wake v) := by
  obtain ⟨u,hu⟩ := fair.1 v
  rw [asleepIff] at hu; push Not at hu
  obtain ⟨k,_,he⟩ := hu
  exact ⟨k,by by_contra! lt; exact (asleepIff ρ t v |>.mp asleep k lt) he,he⟩

end FairFIFO
end EulerianLE
end

section
namespace EulerianLE
variable {deg : ℕ} {Out : Type} {P : NodeProg deg Out}

private theorem firedPort {q : Fin deg → ℕ} {gs : List (Guard deg)} {k n g i}
    (h : fireFrom q gs k = some (n,g,i)) : g ∈ gs ∧ i ∈ g.ports := by
  induction gs generalizing k with
  | nil => simp [fireFrom] at h
  | cons a gs ih =>
    cases e : a.select q with
    | none => simp [fireFrom,e] at h; exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
    | some j => simp [fireFrom,e] at h; obtain ⟨rfl,rfl,rfl⟩ := h
                have hh := List.find?_some e; simp at hh; exact ⟨by simp,hh.1⟩

theorem localOpCount {c z : LConfig P} (op : c.opStep = some z) (i : Fin deg) :
    z.sent i + z.consumed i = c.sent i + c.consumed i ∨
    (z.sent i + z.consumed i = c.sent i + c.consumed i + 1 ∧ c.Touches i) := by
  cases hs : c.status with
  | asleep | completed => simp [LConfig.opStep,hs] at op
  | running s =>
    cases hi : P.step s with
    | send j k =>
      simp [LConfig.opStep,hs,hi] at op; subst z; by_cases e : i=j <;> simp [e,Function.update,LConfig.Touches,hs,hi,Instr.Touches] <;> omega
    | tau k | complete k => simp [LConfig.opStep,hs,hi] at op; subst z; exact Or.inl rfl
    | test gs fl sc =>
      cases hf : fireFrom c.queue gs 0 with
      | none => cases fl <;> simp [LConfig.opStep,hs,hi,hf] at op; subst z; exact Or.inl rfl
      | some tuple =>
        obtain ⟨n,g,j⟩ := tuple; cases hg : g.take <;> simp [LConfig.opStep,hs,hi,hf,hg] at op <;> subst z
        · exact Or.inl rfl
        · by_cases e : i=j
          · subst i; refine Or.inr ⟨by simp [Function.update,Nat.add_assoc],?_⟩; simp only [LConfig.Touches,hs,hi,Instr.Touches]; exact ⟨g,(firedPort hf).1,(firedPort hf).2⟩
          · left; simp [Function.update,e]

/-- The local termination criterion forbids overshooting the port budget. -/
theorem localPortCap {d : ℕ} (h : LocalCond2 P d) {c : LConfig P} (hr : LReach P c) (i : Fin deg) : c.sent i + c.consumed i ≤ d := by
  induction hr with
  | refl => simp [LConfig.init]
  | @tail c z reach step ih =>
    cases step with
    | wake | deliver => exact ih
    | op z op =>
      rcases localOpCount op i with eq|⟨inc,touch⟩
      · omega
      · have ne : c.sent i + c.consumed i ≠ d := fun eq => ((h c reach i).2 eq) c .refl z op touch
        omega

private theorem sentMono {c z : LConfig P} (op : c.opStep = some z) (i : Fin deg) : c.sent i ≤ z.sent i := by
  unfold LConfig.opStep at op; repeat' split at op
  all_goals first | contradiction | (injection op with eq; subst z; dsimp; first | exact le_rfl | (simp only [Function.update_apply]; split <;> simp_all))

/-- Even pulses only observed, not yet consumed, fit into the same budget as prior sends. -/
theorem localObservedCap {d : ℕ} (h : LocalCond2 P d) (drain : LocalCond3 P) {c : LConfig P} (hr : LReach P c) (i : Fin deg) : c.sent i + c.obs i ≤ d := by
  obtain ⟨z,ops,hobs⟩ := drain c hr i
  have aux : LReach P z ∧ c.sent i ≤ z.sent i := by
    clear hobs
    induction ops with
    | refl => exact ⟨hr,le_rfl⟩
    | tail _ op ih => exact ⟨ih.1.tail (.op _ _ op),ih.2.trans (sentMono op i)⟩
  exact (Nat.add_le_add aux.2 hobs).trans (localPortCap h aux.1 i)

end EulerianLE
end

section
namespace EulerianLE
namespace PhaseALocal

variable {deg : Nat} {O Z : Type} (a : NodeProg deg O) (b : O → NodeProg deg Z)

private def before : Option a.State → Status (a.comp b).State Z
  | none => .asleep
  | some s => .running (.inl s)

private def original : Option a.State → Status a.State O
  | none => .asleep
  | some s => .running s

private def pull (c : LConfig (a.comp b)) (r : Option a.State) : LConfig a :=
  ⟨original a r, c.queue, c.sent, c.consumed, c.obs⟩

private def Replays (c : LConfig (a.comp b)) := ∀ r, c.status = before a b r → LReach a (pull a b c r)

private theorem sameEnabled (c : LConfig (a.comp b)) (r : Option a.State) (h : c.status = before a b r) :
    (pull a b c r).enabled = c.enabled := by
  cases r with
  | none => simp [LConfig.enabled, h, before, original, pull]
  | some s => cases hi : a.step s <;> simp [LConfig.enabled, h, before, original, pull, NodeProg.comp, hi]

private theorem replayOp {c z : LConfig (a.comp b)} (op : c.opStep = some z) (ih : Replays a b c) :
    Replays a b z := by
  intro r hr
  cases hs : c.status with
  | asleep | completed => simp [LConfig.opStep, hs] at op
  | running st =>
    cases st with
    | inr bs =>
      obtain ⟨o,t⟩ := bs
      cases hi : (b o).step t with
      | send | tau | complete =>
        simp only [LConfig.opStep, hs, NodeProg.comp, hi, Instr.map] at op
        cases op; cases r <;> cases hr
      | test gs fl sc =>
        cases fl <;> simp only [LConfig.opStep, hs, NodeProg.comp, hi, Instr.map, Option.map] at op
        all_goals repeat' split at op
        all_goals first | contradiction | (cases op; cases r <;> cases hr)
    | inl s =>
      have base := ih (some s) hs
      cases hi : a.step s with
      | send | tau | complete =>
        simp only [LConfig.opStep, hs, NodeProg.comp, hi] at op; cases op
        cases r <;> cases hr
        all_goals apply base.tail; apply LStep.op; simp [LConfig.opStep, pull, original, hi]
      | test gs fl sc =>
        cases hf : fireFrom c.queue gs 0 with
        | none =>
          cases fl <;> simp only [LConfig.opStep, hs, NodeProg.comp, hi, hf, Option.map] at op <;> cases op
          cases r <;> cases hr
          apply base.tail; apply LStep.op; simp [LConfig.opStep, pull, original, hi, hf]
        | some triple =>
          obtain ⟨n,g,i⟩ := triple
          cases ht : g.take <;> simp only [LConfig.opStep, hs, NodeProg.comp, hi, hf, ht, Bool.false_eq_true, ↓reduceIte] at op <;> cases op
          all_goals cases r <;> cases hr
          all_goals apply base.tail; apply LStep.op; simp [LConfig.opStep, pull, original, hi, hf, ht]

private theorem replays {c : LConfig (a.comp b)} (reach : LReach (a.comp b) c) : Replays a b c := by
  induction reach with
  | refl =>
    intro r hr
    cases r with
    | none => exact Relation.ReflTransGen.refl
    | some => simp [before, LConfig.init] at hr
  | @tail prev _ _ step ih =>
    cases step with
    | wake hs =>
      intro r hr
      cases r <;> simp [before, NodeProg.comp] at hr
      subst_vars
      exact (ih none hs).tail (.wake _ rfl)
    | deliver i hdis =>
      intro r hr
      exact (ih r hr).tail (.deliver _ i ((sameEnabled a b prev r hr).trans hdis))
    | op z op => exact replayOp a b op ih

/-- The actual A program is locally reachable up to any A instruction in the
composition, counting *all* deliveries. No phase-isolation hypothesis. -/
theorem activeReach {c : LConfig (a.comp b)} (reach : LReach (a.comp b) c) {s : a.State}
    (hs : c.status = .running (.inl s)) :
    LReach a (⟨.running s, c.queue, c.sent, c.consumed, c.obs⟩ : LConfig a) :=
  replays a b reach (some s) hs

/-- Bound the entire winning observation, not just the single pulse removed by
`take`. This also applies to a peek which removes nothing. -/
theorem testBound {c : LConfig (a.comp b)} (reach : LReach (a.comp b) c) {s : a.State}
    (hs : c.status = .running (.inl s)) {gs fl sc} (hi : a.step s = .test gs fl sc)
    {n g i} (hf : fireFrom c.queue gs 0 = some (n,g,i)) {d : Nat}
    (h2 : LocalCond2 a d) (h3 : LocalCond3 a) : c.sent i + (c.consumed i + max g.need 1) ≤ d := by
  let l : LConfig a := ⟨.running s, c.queue, c.sent, c.consumed, c.obs⟩
  have hr : LReach a l := activeReach a b reach hs
  let z := { l with status := .running (sc n i),
                    obs := Function.update l.obs i (max (l.obs i) (l.consumed i + max g.need 1)) }
  cases ht : g.take with
  | false =>
    have op : l.opStep = some z := by simp [LConfig.opStep, l, z, hi, hf, ht]
    have cap := localObservedCap h2 h3 (hr.tail (.op _ _ op)) i
    simp [z,l] at cap; omega
  | true =>
    let z' := { z with queue := Function.update l.queue i (l.queue i - 1),
                       consumed := Function.update l.consumed i (l.consumed i + 1) }
    have op : l.opStep = some z' := by simp [LConfig.opStep, l, z, z', hi, hf, ht]
    have cap := localObservedCap h2 h3 (hr.tail (.op _ _ op)) i
    simp [z',z,l] at cap; omega

end PhaseALocal
end EulerianLE
end

section
namespace EulerianLE
namespace EdgeBudget

variable {G : Network} {O Z : G.V → Type}
variable (a : ∀ v, NodeProg (G.deg v) (O v)) (b : ∀ v, O v → NodeProg (G.deg v) (Z v))
abbrev programs := fun v => (a v).comp (b v)
variable {tag : Tag (programs a b)}

theorem testBound (ρ : Run (programs a b) tag) (t : Nat) (v : G.V)
    {s : (a v).State} (hs : (ρ.cfg t).status v = .running (.inl s))
    {gs fl sc} (hi : (a v).step s = .test gs fl sc) {n g i}
    (hf : fireFrom ((ρ.cfg t).lens v) gs 0 = some (n,g,i)) {d : Nat}
    (h2 : LocalCond2 (a v) d) (h3 : LocalCond3 (a v)) :
    (ρ.cfg t).sent ⟨v,i⟩ + ((ρ.cfg t).consumed ⟨v,i⟩ + max g.need 1) ≤ d := by
  obtain ⟨obs, hr⟩ := LocalHistory.reachable ρ t v
  exact PhaseALocal.testBound (a v) (b v) hr hs hi hf h2 h3

theorem switchSpent (ρ : Run (programs a b) tag) (t : Nat) (v : G.V)
    {s : (a v).State} (hs : (ρ.cfg t).status v = .running (.inl s))
    {o} (hi : (a v).step s = .complete o) (i : Fin (G.deg v)) {d : Nat}
    (h2 : LocalCond2 (a v) d) : (ρ.cfg t).sent ⟨v,i⟩ + (ρ.cfg t).consumed ⟨v,i⟩ = d := by
  obtain ⟨obs, hr⟩ := LocalHistory.reachable ρ t v
  have reach := PhaseALocal.activeReach (a v) (b v) hr hs
  let c : LConfig (a v) := ⟨.running s, (ρ.cfg t).lens v, fun j => (ρ.cfg t).sent ⟨v,j⟩,
    fun j => (ρ.cfg t).consumed ⟨v,j⟩, obs⟩
  have op : c.opStep = some {c with status := .completed o} := by simp [c, LConfig.opStep, hi]
  exact PulseAccounting.spentOnExit h2 (reach.tail (.op _ _ op)) rfl i

section Monotone
variable {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tg : Tag P} {c z : Config G P}

theorem sentMono (e : Event G) (h : c.step tg e = some z) (p : G.Port) : c.sent p ≤ z.sent p := by
  cases e <;> simp only [Config.step] at h <;> repeat' split at h
  all_goals first | contradiction | (cases h; first | exact le_rfl | (simp only [Function.update_apply]; split <;> simp_all))
end Monotone

private theorem enterB {c z : Config G (programs a b)} (e : Event G) (step : c.step tag e = some z)
    (v : G.V) {out} (now : z.status v = .running (.inr out))
    (new : ∀ bs, c.status v ≠ .running (.inr bs)) :
    ∃ s o, c.status v = .running (.inl s) ∧ (a v).step s = .complete o := by
  by_cases hv : v = LocalHistory.site e
  · subst v
    cases e with
    | deliver p =>
      simp only [Config.step] at step; repeat' split at step
      all_goals first | contradiction | (cases step; exact (new out now).elim)
    | wake v =>
      simp only [Config.step] at step; repeat' split at step
      all_goals first | contradiction | (cases step; simp [LocalHistory.site, programs, NodeProg.comp, Function.update] at now)
    | op v =>
      change z.status v = .running (.inr out) at now
      change ∀ bs, c.status v ≠ .running (.inr bs) at new
      cases hs : c.status v with
      | asleep | completed => simp [Config.step, hs] at step
      | running st =>
        cases st with
        | inr bs => exact (new bs hs).elim
        | inl s =>
          cases hi : (a v).step s with
          | complete o => exact ⟨s,o,hs,hi⟩
          | send | tau =>
            simp only [Config.step, hs, programs, NodeProg.comp, hi] at step
            cases step; simp [Function.update] at now; cases now
          | test gs fl sc =>
            cases fl <;> simp only [Config.step, hs, programs, NodeProg.comp, hi, Option.map] at step
            all_goals repeat' split at step
            all_goals first | contradiction | (cases step; simp [Function.update] at now; cases now)
  · have he := congrArg LConfig.status (LocalHistory.away e step v hv (fun _ => 0))
    exact (new out (he.symm.trans now)).elim

/-- Once the sender is in B, the *two ends combined* have physically sent at
least d pulses on the edge. This remains true forever after the switch, since
physical send counters are monotone. No ghost count of A sends is needed. -/
theorem edgeFull (ρ : Run (programs a b) tag) (t : Nat) (p : G.Port) {d : Nat}
    (h2 : LocalCond2 (a p.1) d) : ∀ bs, (ρ.cfg t).status p.1 = .running (.inr bs) →
      d ≤ (ρ.cfg t).sent p + (ρ.cfg t).sent (G.link p) := by
  induction t with
  | zero => rw [ρ.start]; simp [Config.init]
  | succ t ih =>
    intro bs hb
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1] at hb ⊢; exact ih bs hb
    | some e =>
      rw [he] at h
      apply le_trans _ (Nat.add_le_add (sentMono e h p) (sentMono e h (G.link p)))
      by_cases old : ∃ s, (ρ.cfg t).status p.1 = .running (.inr s)
      · obtain ⟨s, hs⟩ := old; exact ih s hs
      · obtain ⟨s,o,hs,hi⟩ := enterB a b e h p.1 hb (fun st ht => old ⟨st,ht⟩)
        have spent := switchSpent a b ρ t p.1 hs hi p.2 h2
        have ledger := PulseAccounting.ledger ρ t p
        change (ρ.cfg t).sent p + (ρ.cfg t).consumed p = d at spent
        omega

end EdgeBudget
end EulerianLE
end

section
namespace EulerianLE
namespace PhaseSeparation

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tag : Tag P}
variable {c z : Config G P} {d : Nat}

/-- Every B pulse still queued or in flight is too far back to be observed
under the receiver's remaining A budget. Positions are zero-based. -/
private def Beyond (c : Config G P) (d : Nat) : Prop := ∀ p j,
    (c.queue p ++ c.transit p)[j]? = some .second → d ≤ c.sent p + c.consumed p + j

private theorem beyondStep (e : Event G) (h : c.step tag e = some z) (prev : Beyond c d)
    (ledger : ∀ p, c.consumed p + (c.queue p).length + (c.transit p).length = c.sent (G.link p))
    (sends : ∀ v s i n, c.status v = .running s → (P v).step s = .send i n → tag v s = .second →
      d ≤ c.sent ⟨v,i⟩ + c.sent (G.link ⟨v,i⟩)) : Beyond z d := by
  have mono := EdgeBudget.sentMono e h
  cases e with
  | wake v =>
    simp only [Config.step] at h; repeat' split at h
    all_goals first | contradiction | (cases h; exact prev)
  | deliver p =>
    cases ht : c.transit p with
    | nil => simp [Config.step, ht] at h
    | cons a tr =>
      by_cases quiet : c.Quiet
      · simp [Config.step, ht, quiet] at h; subst z
        intro q j hj
        by_cases eq : q = p
        · subst q; apply prev p j
          simpa [ht, List.append_assoc] using hj
        · apply prev q j; simpa [Function.update, eq] using hj
      · simp [Config.step, ht, quiet] at h
  | op v =>
    cases hs : c.status v with
    | asleep | completed => simp [Config.step, hs] at h
    | running s =>
      cases hi : (P v).step s with
      | tau | complete => simp [Config.step, hs, hi] at h; subst z; exact prev
      | send i n =>
        simp [Config.step, hs, hi] at h; subst z
        intro q j hj
        apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right (mono q) _) j)
        change d ≤ c.sent q + c.consumed q + j
        by_cases eq : q = G.link ⟨v,i⟩
        · subst q
          simp only [Function.update_self, ← List.append_assoc, List.getElem?_append] at hj
          split at hj
          · apply prev _ j; simpa only [List.getElem?_append] using hj
          · rename_i hlen
            have htag := List.mem_of_getElem? hj
            simp at htag
            have hd := sends v s i n hs hi htag.symm
            have hb := ledger (G.link ⟨v,i⟩)
            rw [G.link_involutive] at hb
            simp only [List.length_append] at hlen
            omega
        · apply prev q j; simpa [Function.update, eq] using hj
      | test gs fl sc =>
        cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl <;> simp [Config.step, hs, hi, hf] at h; subst z; exact prev
        | some triple =>
          obtain ⟨n,g,i⟩ := triple
          cases ht : g.take with
          | false => simp [Config.step, hs, hi, hf, ht] at h; subst z; exact prev
          | true =>
            simp [Config.step, hs, hi, hf, ht] at h; subst z
            intro q j hj
            by_cases eq : q = ⟨v,i⟩
            · subst q
              have hk := PulseAccounting.firedLength hf
              simp only [Config.lens] at hk
              cases hq : c.queue ⟨v,i⟩ with
              | nil => simp [hq] at hk
              | cons a tl =>
                have hold : (c.queue ⟨v,i⟩ ++ c.transit ⟨v,i⟩)[j+1]? = some .second := by
                  simpa [hq] using hj
                have hb := prev _ _ hold
                simp [Function.update]; omega
            · have hb := prev q j (by simpa [Function.update, eq] using hj)
              simpa [Function.update, eq] using hb

variable {In O Z : G.V → Type} (A : Algorithm G.V G.deg In O) (B : Algorithm G.V G.deg O Z)
variable (x : ∀ v, In v) (ρ : Run ((A.comp B).progs x) (compTag A B x))

private theorem beyondRun (h2 : ∀ v, LocalCond2 (A v (x v)) d) (t : Nat) : Beyond (ρ.cfg t) d := by
  induction t with
  | zero => rw [ρ.start]; simp [Beyond, Config.init]
  | succ t ih =>
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1]; exact ih
    | some e =>
      rw [he] at h
      apply beyondStep e h ih (PulseAccounting.ledger ρ t)
      intro v s i n hs _ htag
      cases s with
      | inl => contradiction
      | inr bs => exact EdgeBudget.edgeFull (A.progs x) B ρ t ⟨v,i⟩ (h2 v) bs hs

/-- The A-side safety conjunct of Theorem 8, on the mission's actual tagged
composition. Neither fairness, A termination, nor condition (1) is needed. -/
theorem noBObservedInA (h2 : ∀ v, LocalCond2 (A v (x v)) d)
    (h3 : ∀ v, LocalCond3 (A v (x v))) (t : Nat) (v : G.V) {s : (A v (x v)).State}
    (hs : (ρ.cfg t).status v = .running (.inl s)) : Phase.second ∉ (ρ.cfg t).observed v := by
  cases hi : (A v (x v)).step s with
  | send | tau | complete => simp [Config.observed, hs, Algorithm.progs, Algorithm.comp, NodeProg.comp, hi]
  | test gs fl sc =>
    cases hf : fireFrom ((ρ.cfg t).lens v) gs 0 with
    | none => simp [Config.observed, hs, Algorithm.progs, Algorithm.comp, NodeProg.comp, hi, hf]
    | some triple =>
      obtain ⟨n,g,i⟩ := triple
      simp only [Config.observed, hs, Algorithm.progs, Algorithm.comp, NodeProg.comp, hi, hf]
      intro mem
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp mem
      have hjk : j < max g.need 1 := by simp at hj; omega
      have hjq : j < ((ρ.cfg t).queue ⟨v,i⟩).length := by simp at hj; omega
      have hit : (((ρ.cfg t).queue ⟨v,i⟩) ++ ((ρ.cfg t).transit ⟨v,i⟩))[j]? = some .second := by
        simp [List.getElem?_append, hjq]; simpa using he
      have low := beyondRun A B x ρ h2 t ⟨v,i⟩ j hit
      have high := EdgeBudget.testBound (A.progs x) B ρ t v hs hi hf (h2 v) (h3 v)
      omega

/-- The test in the projected standalone A configuration will therefore select
exactly the same guard and port (or block/fall through in exactly the same way). -/
theorem sameTestInA (h2 : ∀ v, LocalCond2 (A v (x v)) d)
    (h3 : ∀ v, LocalCond3 (A v (x v))) (t : Nat) (v : G.V) {s : (A v (x v)).State}
    (hs : (ρ.cfg t).status v = .running (.inl s)) {gs fl sc} (hi : (A v (x v)).step s = .test gs fl sc) :
    fireFrom (fun i => (((ρ.cfg t).queue ⟨v,i⟩).filter (· == Phase.first)).length) gs 0 =
      fireFrom ((ρ.cfg t).lens v) gs 0 := by
  apply GuardReplay.replay (fun i => (ρ.cfg t).queue ⟨v,i⟩)
  intro n g i hf
  change fireFrom ((ρ.cfg t).lens v) gs 0 = some (n,g,i) at hf
  simpa only [Config.observed, hs, Algorithm.progs, Algorithm.comp, NodeProg.comp, hi, hf] using
    noBObservedInA A B x ρ h2 h3 t v hs

end PhaseSeparation
end EulerianLE
end

section
namespace EulerianLE
namespace QuietExit

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tag : Tag P}
variable {c z : Config G P}

private theorem doneStep (e : Event G) (step : c.step tag e = some z) (v : G.V) {o : Out v}
    (done : c.status v = .completed o) : z.status v = .completed o ∧
      ∀ i, z.consumed ⟨v,i⟩ = c.consumed ⟨v,i⟩ := by
  by_cases hv : v = LocalHistory.site e
  · subst v; cases e with
    | op v => change c.status v = .completed o at done; simp [Config.step, done] at step
    | wake v => change c.status v = .completed o at done; simp [Config.step, done] at step
    | deliver p =>
      simp only [Config.step] at step; repeat' split at step
      all_goals first | contradiction | (cases step; exact ⟨done,fun _ => rfl⟩)
  · have h := LocalHistory.away e step v hv fun _ => 0
    exact ⟨(congrArg LConfig.status h).trans done, fun i => congrFun (congrArg LConfig.consumed h) i⟩

theorem frozen (ρ : Run P tag) {t u : ℕ} (htu : t ≤ u) {v : G.V} {o : Out v}
    (done : (ρ.cfg t).status v = .completed o) : (ρ.cfg u).status v = .completed o ∧
      ∀ i, (ρ.cfg u).consumed ⟨v,i⟩ = (ρ.cfg t).consumed ⟨v,i⟩ := by
  induction u, htu using Nat.le_induction with
  | base => exact ⟨done, fun _ => rfl⟩
  | succ u _ ih =>
    have h := ρ.next u; cases he : ρ.ev u with
    | none => rw [he] at h; rwa [h.1]
    | some e => rw [he] at h; obtain ⟨hd,f⟩ := doneStep e h v ih.1; exact ⟨hd,fun i => (f i).trans (ih.2 i)⟩

theorem sentMono (ρ : Run P tag) {t u : ℕ} (htu : t ≤ u) (p : G.Port) :
    (ρ.cfg t).sent p ≤ (ρ.cfg u).sent p := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    have h := ρ.next u; cases he : ρ.ev u with
    | none => rw [he] at h; rwa [h.1]
    | some e => rw [he] at h; exact ih.trans (EdgeBudget.sentMono e h p)

private theorem balanced (ρ : Run P tag) (t : Nat) (done : ∀ v, ∃ o, (ρ.cfg t).status v = .completed o)
    (h1 : ∀ v, LocalCond1 (P v)) (p : G.Port) : (ρ.cfg t).sent (G.link p) = (ρ.cfg t).consumed p := by
  have node v : ∑ i, (ρ.cfg t).sent ⟨v,i⟩ = ∑ i, (ρ.cfg t).consumed ⟨v,i⟩ := by
    obtain ⟨o,ho⟩ := done v
    obtain ⟨obs,reach⟩ := LocalHistory.reachable ρ t v
    apply h1 v _ reach
    simp [LocalHistory.view, ho, Status.isDone]
  let link : G.Port ≃ G.Port := ⟨G.link,G.link,G.link_involutive,G.link_involutive⟩
  have eq : (∑ q : G.Port, (ρ.cfg t).sent (G.link q)) = ∑ q, (ρ.cfg t).consumed q := by
    calc
      _ = ∑ q, (ρ.cfg t).sent q := link.sum_comp _
      _ = _ := by simp only [Network.Port,Fintype.sum_sigma]; exact Finset.sum_congr rfl fun v _ => node v
  have le (q : G.Port) : (ρ.cfg t).consumed q ≤ (ρ.cfg t).sent (G.link q) := by
    have := PulseAccounting.ledger ρ t q; omega
  by_contra hn
  have lt := Finset.sum_lt_sum (fun q (_ : q ∈ Finset.univ) => le q) ⟨p,Finset.mem_univ _,lt_of_le_of_ne (le p) (Ne.symm hn)⟩
  omega

private theorem futureBalanced (ρ : Run P tag) (term : ∀ v, ∃ o, ρ.CompletesWith v o)
    (h1 : ∀ v, LocalCond1 (P v)) (k : ℕ) : ∃ T ≥ k, ∀ p,
      (ρ.cfg T).sent (G.link p) = (ρ.cfg T).consumed p := by
  classical
  choose out time htime using term
  let T := max (Finset.univ.sup time) k
  have upper (w : G.V) : time w ≤ T := (Finset.le_sup (f := time) (Finset.mem_univ w)).trans (le_max_left ..)
  exact ⟨T,le_max_right ..,balanced ρ T (fun w => ⟨out w,(frozen ρ (upper w) (htime w)).1⟩) h1⟩

theorem emptyAfter (ρ : Run P tag) (term : ∀ v, ∃ o, ρ.CompletesWith v o)
    (h1 : ∀ v, LocalCond1 (P v)) (t : ℕ) (p : G.Port) {o : Out p.1}
    (hd : (ρ.cfg t).status p.1 = .completed o) : (ρ.cfg t).queue p = [] := by
  obtain ⟨T,ht,bal⟩ := futureBalanced ρ term h1 t
  have hm := sentMono ρ ht (G.link p)
  rw [bal, (frozen ρ ht hd).2 p.2] at hm
  change (ρ.cfg t).sent (G.link p) ≤ (ρ.cfg t).consumed p at hm
  have h := PulseAccounting.ledger ρ t p
  exact List.length_eq_zero_iff.mp (by omega)

/-- Termination lets us move any two times past the final A completion. The
local completed-state sum balances and the FIFO ledger then force balance at
*each* port. This is the exact quiescence property defined by the mission. -/
theorem quiescentOfCompletes (ρ : Run P tag) (term : ∀ v, ∃ o, ρ.CompletesWith v o)
    (h1 : ∀ v, LocalCond1 (P v)) : ρ.Quiescent := by
  intro v t hex i t'
  obtain ⟨o, ho⟩ : ∃ o, (ρ.cfg (t+1)).status v = .completed o := by
    cases hh : (ρ.cfg (t+1)).status v with
    | completed o => exact ⟨o,rfl⟩
    | asleep | running => have hd := hex.2; simp [hh,Status.isDone] at hd
  obtain ⟨T,hT,bal⟩ := futureBalanced ρ term h1 (max (t+1) t')
  exact (sentMono ρ ((le_max_right ..).trans hT) _).trans_eq
    ((bal ⟨v,i⟩).trans ((frozen ρ ((le_max_left ..).trans hT) ho).2 i))

theorem quiescentOn {In : G.V → Type} (A : Algorithm G.V G.deg In Out) (I : Set (∀ v, In v))
    (term : TerminatesOn A I) (h1 : ∀ x ∈ I, ∀ v, LocalCond1 (A v (x v))) : QuiescentOn A I :=
  ⟨term,fun x hx ρ fair => quiescentOfCompletes ρ (term x hx ρ fair) (h1 x hx)⟩

end QuietExit
end EulerianLE
end

section
namespace EulerianLE
namespace Projected

variable {G : Network} {In O Z : G.V → Type}
variable (A : Algorithm G.V G.deg In O) (B : Algorithm G.V G.deg O Z) (x : ∀ v, In v)
abbrev AC := Config G (A.progs x)
abbrev CC := Config G ((A.comp B).progs x)

def firsts (xs : List Phase) := xs.filter (· == Phase.first)

def Front {σ O' Z' : Type} {τ : O' → Type} : Status (σ ⊕ Σ o, τ o) Z' → Prop
  | .asleep | .running (.inl _) => True
  | _ => False

def Agrees {σ O' Z' : Type} {τ : O' → Type} : Status (σ ⊕ Σ o, τ o) Z' → Status σ O' → Prop
  | .asleep, a => a = .asleep
  | .running (.inl s), a => a = .running s
  | .running (.inr ⟨o,_⟩), a => a = .completed o
  | .completed _, a => ∃ o, a = .completed o

/-- Queues agree exactly until handoff. Thereafter a B operation may remove a
pulse from the real queue, but cannot put an A pulse there unaccounted for. -/
structure Matches (c : CC A B x) (a : AC A x) : Prop where
  status : ∀ v, Agrees (c.status v) (a.status v)
  flight : ∀ p, a.transit p = firsts (c.transit p)
  queue : ∀ p : G.Port, Front (c.status p.1) → a.queue p = firsts (c.queue p)
  retained : ∀ p, Phase.first ∈ c.queue p → Phase.first ∈ a.queue p

def keep (c : CC A B x) : Option (Event G) → Option (Event G)
  | some (.wake v) => some (.wake v)
  | some (.op v) => match c.status v with
    | .running (.inl _) => some (.op v)
    | _ => none
  | some (.deliver p) => match c.transit p with
    | .first :: _ => some (.deliver p)
    | _ => none
  | none => none

variable {A B x} {c : CC A B x} {a : AC A x}

theorem asleep (m : Matches A B x c a) (v : G.V) : a.status v = .asleep ↔ c.status v = .asleep := by
  have h := m.status v
  cases hc : c.status v with
  | asleep => rw [hc] at h; exact ⟨fun _ => rfl,fun _ => h⟩
  | completed => rw [hc] at h; obtain ⟨o,ho⟩ := h; simp [ho]
  | running s => cases s <;> simp_all [Agrees]

variable (A B x) (ρ : Run ((A.comp B).progs x) (compTag A B x))
abbrev events (t : Nat) := keep A B x (ρ.cfg t) (ρ.ev t)

/-- The time-indexed one-step relation, before deleting idle steps. -/
structure Replay where
  state : Nat → AC A x
  start : state 0 = Config.init _
  matchesAt : ∀ t, Matches A B x (ρ.cfg t) (state t)
  move : ∀ t e, events A B x ρ t = some e → (state t).step (stdTag _) e = some (state (t+1))
  silent : ∀ t, events A B x ρ t = none → state (t+1) = state t

variable {A B x ρ} {d : Nat}

theorem enabledInA (pureA : PureA ρ)
    {t} {a : AC A x} (m : Matches A B x (ρ.cfg t) a) (v : G.V) (enabled : a.enabled v = true) :
    (ρ.cfg t).enabled v = true ∧ ∃ s, (ρ.cfg t).status v = .running (.inl s) := by
  have h := m.status v
  cases hc : (ρ.cfg t).status v with
  | asleep => rw [hc] at h; change a.status v = .asleep at h; simp [Config.enabled,h] at enabled
  | completed => rw [hc] at h; obtain ⟨o,ho⟩ := h; simp [Config.enabled,ho] at enabled
  | running st => cases st with
    | inr bs => rw [hc] at h; change a.status v = .completed bs.1 at h; simp [Config.enabled,h] at enabled
    | inl s =>
      refine ⟨?_,⟨s,rfl⟩⟩; rw [hc] at h; change a.status v = .running s at h
      have hl : a.lens v = fun i => (firsts ((ρ.cfg t).queue ⟨v,i⟩)).length := by
        funext i; exact congrArg List.length (m.queue ⟨v,i⟩ (by change Front ((ρ.cfg t).status v); simp [hc,Front]))
      cases hi : (A v (x v)).step s with
      | send | tau | complete => simp [Config.enabled,hc,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi]
      | test gs fl sc =>
        have hf := pureA.sameTest t v hc hi
        simp only [Config.enabled,h,Algorithm.progs,hi,hl,firsts,hf] at enabled
        simpa [Config.enabled,hc,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] using enabled

private theorem respond (r : Replay A B x ρ) (fair : IsFair ρ) (t : Nat) (p : G.Port)
    (pending : (r.state t).transit p ≠ []) : ∃ k, t ≤ k ∧ events A B x ρ k = some (.deliver p) := by
  have m := (r.matchesAt t).flight p
  have hm : Phase.first ∈ (ρ.cfg t).transit p := by
    by_contra hn
    apply pending; rw [m]; apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha; simp [firsts] at ha; exact hn (ha.2 ▸ ha.1)
  obtain ⟨k,hk,he,rest,ht⟩ := FairFIFO.taggedDelivery ρ fair t p .first hm
  exact ⟨k,hk,by simp [events,keep,he,ht]⟩

private theorem terminal (r : Replay A B x ρ) (fair : IsFair ρ)
    (pureA : PureA ρ)
    (t : Nat) (tail : ∀ k, t ≤ k → events A B x ρ k = none) (e : Event G) :
    (r.state t).step (stdTag _) e = none := by
  cases e with
  | wake v =>
    cases h : (r.state t).status v with
    | asleep =>
      obtain ⟨k,hk,he⟩ := FairFIFO.futureWake ρ fair ((asleep (r.matchesAt t) v).mp h)
      have := tail k hk; simp [events,keep,he] at this
    | running | completed => simp [Config.step,h]
  | deliver p =>
    by_cases h : (r.state t).transit p = []
    · simp [Config.step,h]
    · obtain ⟨k,hk,he⟩ := respond r fair t p h; rw [tail k hk] at he; contradiction
  | op v =>
    by_cases h : (r.state t).enabled v = true
    · obtain ⟨hc,s,hs⟩ := enabledInA pureA (r.matchesAt t) v h
      have he := SchedulerGate.nextOp ρ t v hc
      have := tail t le_rfl; simp [events,keep,he,hs] at this
    · have hp := SchedulerGate.opPossible (tag := stdTag _) (c := r.state t) v
      cases eq : (r.state t).step (stdTag _) (.op v) <;> simp_all

noncomputable def standalone (r : Replay A B x ρ) (fair : IsFair ρ)
    (pureA : PureA ρ) : Run (A.progs x) (stdTag _) where
  cfg n := r.state (PulseProjection.start (events A B x ρ) n)
  ev := PulseProjection.kept (events A B x ρ)
  start := r.start
  next t := by
    have h := PulseProjection.runNext _ _ r.silent (fun c => c.step (stdTag _)) r.move (terminal r fair pureA) t
    cases he : PulseProjection.kept (events A B x ρ) t <;> simpa only [he] using h

theorem standFair (r : Replay A B x ρ) (fair : IsFair ρ)
    (pureA : PureA ρ) : IsFair (standalone r fair pureA) := by
  constructor
  · intro v; obtain ⟨t,h⟩ := fair.1 v
    exact PulseProjection.visits _ _ r.silent (fun a => a.status v ≠ .asleep) ⟨t,fun ha => h ((asleep (r.matchesAt t) v).mp ha)⟩
  · intro t p hp
    exact PulseProjection.responds (events A B x ρ) r.state (fun a => a.transit p ≠ []) (Event.deliver p) (fun u => respond r fair u p) t hp

theorem noAInB (r : Replay A B x ρ) (fair : IsFair ρ) {I : Set (∀ v, In v)} (hx : x ∈ I)
    (term : TerminatesOn A I) (h1 : ∀ v, LocalCond1 (A v (x v)))
    (h2 : ∀ v, LocalCond2 (A v (x v)) d) (h3 : ∀ v, LocalCond3 (A v (x v)))
    (t : Nat) (v : G.V) {bs} (hb : (ρ.cfg t).status v = .running (.inr bs)) :
    Phase.first ∉ (ρ.cfg t).observed v := by
  have pureA : PureA ρ := fun t v _ => PhaseSeparation.noBObservedInA A B x ρ h2 h3 t v
  let α := standalone r fair pureA
  obtain ⟨n,_,hl,hu⟩ := PulseProjection.cover (events A B x ρ) (n := 0) (t := t) (Nat.zero_le _)
  have align : r.state t = α.cfg n := PulseProjection.inBlock _ _ r.silent hl hu
  have hd := (r.matchesAt t).status v; rw [hb] at hd; change (r.state t).status v = .completed bs.1 at hd
  have no (i : Fin (G.deg v)) : Phase.first ∉ (ρ.cfg t).queue ⟨v,i⟩ := by
    intro hm; have hot := (r.matchesAt t).retained ⟨v,i⟩ hm
    rw [align] at hot hd
    have empty := QuietExit.emptyAfter α (term x hx α (standFair r fair pureA)) h1 n ⟨v,i⟩ hd
    simp [empty] at hot
  intro hm; unfold Config.observed at hm; repeat' split at hm
  all_goals first | contradiction | exact no _ (List.mem_of_mem_take hm)

end Projected
end EulerianLE
end

section
namespace EulerianLE.Projected
variable {G : Network} {In O Z : G.V → Type}
variable {A : Algorithm G.V G.deg In O} {B : Algorithm G.V G.deg O Z} {x : ∀ v, In v}
variable {c : CC A B x} {a : AC A x}

private theorem statusUpdate (m : Matches A B x c a) {v : G.V} {cs as'}
    (ok : Agrees cs as') (front : Front cs → Front (c.status v)) :
    Matches A B x {c with status := Function.update c.status v cs}
      {a with status := Function.update a.status v as'} := by
  refine ⟨?_,m.flight,?_,m.retained⟩
  · intro w; by_cases h : w = v
    · subst w; simpa [Function.update] using ok
    · simpa [Function.update,h] using m.status w
  · intro p hp; apply m.queue p
    by_cases h : p.1 = v
    · cases p with | mk w i => change w = v at h; subst w; exact front (by simpa [Function.update] using hp)
    · simpa [Function.update,h] using hp

private theorem bUpdate (m : Matches A B x c a) {v : G.V} {cs}
    (ok : Agrees cs (a.status v)) (front : ¬Front cs) :
    Matches A B x {c with status := Function.update c.status v cs} a := by
  simpa using statusUpdate m ok (fun h => (front h).elim)

private theorem changeFlight (m : Matches A B x c a) (p : G.Port) (xs ys : List Phase)
    (h : ys = firsts xs) : Matches A B x {c with transit := Function.update c.transit p xs}
      {a with transit := Function.update a.transit p ys} := by
  refine ⟨m.status,?_,m.queue,m.retained⟩; intro q
  by_cases eq : q = p
  · subst q; simpa using h
  · simpa [Function.update_of_ne eq] using m.flight q

private theorem changeQueue (m : Matches A B x c a) (p : G.Port) (xs ys : List Phase)
    (h : Front (c.status p.1) → ys = firsts xs) (keep : Phase.first ∈ xs → Phase.first ∈ ys) :
    Matches A B x {c with queue := Function.update c.queue p xs}
      {a with queue := Function.update a.queue p ys} := by
  refine ⟨m.status,m.flight,?_,?_⟩ <;> intro q <;> by_cases eq : q = p
  · subst q; simpa using h
  · simpa [Function.update_of_ne eq] using m.queue q
  · subst q; simpa using keep
  · simpa [Function.update_of_ne eq] using m.retained q

private theorem bTake (m : Matches A B x c a) (p : G.Port) (h : ¬Front (c.status p.1)) :
    Matches A B x {c with queue := Function.update c.queue p (c.queue p).tail} a := by
  simpa using changeQueue m p (c.queue p).tail (a.queue p) (fun hf => (h hf).elim)
    (fun hm => m.retained p (List.mem_of_mem_tail hm))

variable {ρ : Run ((A.comp B).progs x) (compTag A B x)} {d : ℕ}
variable (pureA : PureA ρ)

include pureA in
private theorem quiet {t : ℕ} (m : Matches A B x (ρ.cfg t) a) (hc : (ρ.cfg t).Quiet) : a.Quiet := by
  intro w; cases he : a.enabled w with
  | false => rfl
  | true => have h := (enabledInA pureA m w he).1; simp [hc w] at h

private def StepOK (c' : CC A B x) (a : AC A x) : Option (Event G) → Prop
  | none => Matches A B x c' a
  | some e => ∃ a', a.step (stdTag _) e = some a' ∧ Matches A B x c' a'

include pureA in
private theorem wakeOK {t} (m : Matches A B x (ρ.cfg t) a) (v : G.V) {z}
    (step : (ρ.cfg t).step (compTag A B x) (.wake v) = some z) :
    StepOK z a (keep A B x (ρ.cfg t) (some (.wake v))) := by
  cases hc : (ρ.cfg t).status v <;> simp [Config.step,hc] at step
  obtain ⟨hq,rfl⟩ := step
  have ha := (asleep m v).mpr hc
  refine ⟨_,by simp [Config.step,ha,quiet pureA m hq] <;> rfl,?_⟩
  exact statusUpdate m rfl (by simp [hc,Front])

include pureA in
private theorem deliverOK {t} (m : Matches A B x (ρ.cfg t) a) (p : G.Port) {z}
    (step : (ρ.cfg t).step (compTag A B x) (.deliver p) = some z) :
    StepOK z a (keep A B x (ρ.cfg t) (some (.deliver p))) := by
  cases hh : (ρ.cfg t).transit p with
  | nil => simp [Config.step,hh] at step
  | cons h tl =>
    simp [Config.step,hh] at step; obtain ⟨hq,rfl⟩ := step
    have ha := m.flight p; rw [hh] at ha
    cases h with
    | first =>
      simp [firsts] at ha
      simp only [keep,hh,StepOK]; refine ⟨_,by simp [Config.step,ha,quiet pureA m hq] <;> rfl,?_⟩
      exact changeFlight (changeQueue m p _ _ (fun hf => by simp [m.queue p hf,firsts])
        (fun _ => by simp)) p _ _ rfl
    | second =>
      have hq' := changeQueue m p ((ρ.cfg t).queue p ++ [.second]) (a.queue p)
        (fun hf => by simp [m.queue p hf,firsts]) (by simpa using m.retained p)
      have hf := changeFlight hq' p tl (a.transit p) (by simpa [firsts] using ha)
      simpa [keep,hh,StepOK] using hf

private theorem aChange (m : Matches A B x c a) (v : G.V) (s : (A v (x v)).State)
    (front : Front (c.status v)) : Matches A B x
    {c with status := Function.update c.status v (.running (.inl s))}
    {a with status := Function.update a.status v (.running s)} := statusUpdate m rfl (fun _ => front)

private theorem aFinish (m : Matches A B x c a) (v : G.V) (o : O v) : Matches A B x
    {c with status := Function.update c.status v (.running (.inr ⟨o,(B v o).init⟩))}
    {a with status := Function.update a.status v (.completed o)} := statusUpdate m rfl False.elim

private theorem bChange (m : Matches A B x c a) (v : G.V) (o : O v) (s : (B v o).State)
    (hd : a.status v = .completed o) : Matches A B x
    {c with status := Function.update c.status v (.running (.inr ⟨o,s⟩))} a := bUpdate m hd id

private theorem bFinish (m : Matches A B x c a) (v : G.V) (z : Z v) {o : O v}
    (hd : a.status v = .completed o) : Matches A B x
    {c with status := Function.update c.status v (.completed z)} a := bUpdate m ⟨o,hd⟩ id

private theorem aTake (m : Matches A B x c a) (p : G.Port) (hf : Front (c.status p.1))
    (head : ∃ xs, c.queue p = .first :: xs) : Matches A B x
    {c with queue := Function.update c.queue p (c.queue p).tail}
    {a with queue := Function.update a.queue p (a.queue p).tail} := by
  obtain ⟨xs,hxs⟩ := head
  apply changeQueue m <;> simp [m.queue p hf,hxs,firsts]

private theorem aSend (m : Matches A B x c a) (p : G.Port) : Matches A B x
    {c with transit := Function.update c.transit p (c.transit p ++ [.first])}
    {a with transit := Function.update a.transit p (a.transit p ++ [.first])} :=
  changeFlight m p _ _ (by simp [m.flight p,firsts])

private theorem bSend (m : Matches A B x c a) (p : G.Port) : Matches A B x
    {c with transit := Function.update c.transit p (c.transit p ++ [.second])} a := by
  simpa using changeFlight m p (c.transit p ++ [.second]) (a.transit p) (by simp [m.flight p,firsts])

include pureA in
private theorem aOp {t} (m : Matches A B x (ρ.cfg t) a) (v : G.V) {s} {z}
    (hs : (ρ.cfg t).status v = .running (.inl s))
    (step : (ρ.cfg t).step (compTag A B x) (.op v) = some z) :
    StepOK z a (keep A B x (ρ.cfg t) (some (.op v))) := by
  simp only [keep,hs,StepOK]
  have ha := m.status v; rw [hs] at ha; change a.status v = .running s at ha
  have front : Front ((ρ.cfg t).status v) := by simp [hs,Front]
  cases hi : (A v (x v)).step s with
  | tau n =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] at step; subst z
    exact ⟨_,by simp [Config.step,ha,Algorithm.progs,hi] ,aChange m v n front⟩
  | complete o =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] at step; subst z
    exact ⟨_,by simp [Config.step,ha,Algorithm.progs,hi] ,aFinish m v o⟩
  | send i n =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] at step; subst z
    refine ⟨_,by simp [Config.step,ha,Algorithm.progs,hi]; rfl,?_⟩
    have frm := (aChange (aSend m (G.link ⟨v,i⟩)) v n front)
    exact ⟨frm.status, frm.flight, frm.queue, frm.retained⟩
  | test gs fl sc =>
    have lens : a.lens v = fun i => (firsts ((ρ.cfg t).queue ⟨v,i⟩)).length :=
      funext fun i => congrArg List.length (m.queue ⟨v,i⟩ front)
    have same : fireFrom (a.lens v) gs 0 = fireFrom ((ρ.cfg t).lens v) gs 0 := by
      rw [lens]; exact pureA.sameTest t v hs hi
    cases hf : fireFrom ((ρ.cfg t).lens v) gs 0 with
    | none =>
      cases fl with
      | none => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] at step
      | some n =>
        simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] at step; subst z
        exact ⟨_,by simp [Config.step,ha,Algorithm.progs,hi,same,hf] ,aChange m v n front⟩
    | some triple =>
      obtain ⟨j,g,i⟩ := triple
      cases take : g.take with
      | false =>
        simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf,take] at step; subst z
        exact ⟨_,by simp [Config.step,ha,Algorithm.progs,hi,same,hf,take] ,aChange m v (sc j i) front⟩
      | true =>
        have head : ∃ xs, (ρ.cfg t).queue ⟨v,i⟩ = Phase.first :: xs := by
          have len := PulseAccounting.firedLength hf
          change max g.need 1 ≤ ((ρ.cfg t).queue ⟨v,i⟩).length at len
          have no := pureA t v s hs
          simp only [Config.observed,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] at no
          cases hh : (ρ.cfg t).queue ⟨v,i⟩ with
          | nil => simp [hh] at len
          | cons b xs => cases b with
            | first => exact ⟨xs,rfl⟩
            | second => rw [hh] at no; cases hk : max g.need 1 with
                        | zero => omega
                        | succ k => simp [hk] at no
        simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf,take] at step; subst z
        refine ⟨_,by simp [Config.step,ha,Algorithm.progs,hi,same,hf,take]; rfl,?_⟩
        have frm := (aChange (aTake m ⟨v,i⟩ front head) v (sc j i) front)
        exact ⟨frm.status, frm.flight, frm.queue, frm.retained⟩

private theorem bOp {t} (m : Matches A B x (ρ.cfg t) a) (v : G.V) {o : O v} {s : (B v o).State} {z}
    (hs : (ρ.cfg t).status v = .running (.inr ⟨o,s⟩))
    (step : (ρ.cfg t).step (compTag A B x) (.op v) = some z) :
    StepOK z a (keep A B x (ρ.cfg t) (some (.op v))) := by
  simp only [keep,hs,StepOK]
  have ha := m.status v; rw [hs] at ha; change a.status v = .completed o at ha
  cases hi : (B v o).step s with
  | tau n =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map] at step; subst z
    exact bChange m v o n ha
  | complete u =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map] at step; subst z
    exact bFinish m v u ha
  | send i n =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map] at step; subst z
    have frm := (bChange (bSend m (G.link ⟨v,i⟩)) v o n ha)
    exact ⟨frm.status, frm.flight, frm.queue, frm.retained⟩
  | test gs fl sc =>
    cases hf : fireFrom ((ρ.cfg t).lens v) gs 0 with
    | none =>
      cases fl with
      | none => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,hf] at step
      | some n =>
        simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,hf] at step; subst z
        exact bChange m v o n ha
    | some triple =>
      obtain ⟨j,g,i⟩ := triple
      cases ht : g.take with
      | false =>
        simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,hf,ht] at step; subst z
        exact bChange m v o (sc j i) ha
      | true =>
        simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,hf,ht] at step; subst z
        have nfront : ¬ Front ((ρ.cfg t).status v) := by simp [hs,Front]
        have frm := (bChange (bTake m ⟨v,i⟩ nfront) v o (sc j i) ha)
        exact ⟨frm.status, frm.flight, frm.queue, frm.retained⟩

include pureA in
private theorem each {t} (m : Matches A B x (ρ.cfg t) a) : StepOK (ρ.cfg (t+1)) a (events A B x ρ t) := by
  have step := ρ.next t
  cases he : ρ.ev t with
  | none => rw [he] at step; simpa [events,he,keep,StepOK,step.1] using m
  | some e =>
    rw [he] at step; simp only [events,he]
    cases e with
    | wake v => exact wakeOK pureA m v step
    | deliver p => exact deliverOK pureA m p step
    | op v =>
      cases hs : (ρ.cfg t).status v with
      | asleep | completed => simp [Config.step,hs] at step
      | running st => cases st with
        | inl s => exact aOp pureA m v hs step
        | inr bs => obtain ⟨o,s⟩ := bs; exact bOp m v hs step

private def simulate (ρ : Run ((A.comp B).progs x) (compTag A B x)) : ℕ → AC A x
  | 0 => Config.init _
  | t+1 => let a := simulate ρ t
           match events A B x ρ t with
           | none => a
           | some e => (a.step (stdTag _) e).getD a

/-- Run the retained operations in real time first. The invariant keeps the old
A output even after B has completed; no oracle for that output is needed. -/
def replay : Replay A B x ρ := by
  have inv (t : ℕ) : Matches A B x (ρ.cfg t) (simulate ρ t) := by
    induction t with
    | zero => rw [ρ.start]; exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => id⟩
    | succ t ih =>
      have ok := each pureA ih
      cases he : events A B x ρ t with
      | none => simpa only [simulate,he] using (show Matches A B x (ρ.cfg (t+1)) _ from by simpa [he,StepOK] using ok)
      | some e => rw [he] at ok; obtain ⟨z,hz,hm⟩ := ok; simpa only [simulate,he,hz,Option.getD_some] using hm
  refine ⟨simulate ρ,rfl,inv,?_,?_⟩
  · intro t e he; have ok := each pureA (inv t); rw [he] at ok; obtain ⟨z,hz,_⟩ := ok
    simp only [simulate,he,hz,Option.getD_some]
  · intro t he; simp only [simulate,he]

end EulerianLE.Projected
end

section
namespace PulseProjection
variable {E S V : Type} (event : ℕ → Option E)

def tracePrefix (observe : ℕ → Option V) (t : ℕ) := (List.range t).filterMap observe

/-- When a block drops only silent observations, finite prefixes on the two
clocks agree in both directions, including after the last retained event. -/
theorem traceClock (old new : ℕ → Option V) (skip : ∀ t, event t = none → old t = none)
    (align : ∀ n, new n = old (last event (start event n))) : EulerianLE.SameSeq (tracePrefix old) (tracePrefix new) := by
  have one (obs : ℕ → Option V) (t : ℕ) : tracePrefix obs (t+1) = tracePrefix obs t ++ (obs t).toList := by
    simp [tracePrefix,List.range_succ]; cases h : obs t <;> simp [List.filterMap,h]
  have silent (t : ℕ) (e : event t = none) : tracePrefix old (t+1) = tracePrefix old t := by simp [one,skip t e]
  have equal (n : ℕ) : tracePrefix old (start event n) = tracePrefix new n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have le : start event n ≤ last event (start event n) := by have := start_lt event n; change _ < last event _ + 1 at this; omega
      have atLast := inBlock event (tracePrefix old) silent le (Nat.lt_succ_self _)
      change tracePrefix old (last event (start event n)+1) = _; rw [one,one,align,atLast,ih]
  constructor
  · intro t; obtain ⟨n,_,hl,hu⟩ := cover event (n := 0) (t := t) (Nat.zero_le _); exact ⟨n,(inBlock event _ silent hl hu).trans (equal n)⟩
  · intro n; exact ⟨_,equal n⟩

end PulseProjection
end

section
namespace EulerianLE.ComposableA
open Projected
variable {G : Network} {In O Z : G.V → Type} {A : Algorithm G.V G.deg In O} {B : Algorithm G.V G.deg O Z} {x : ∀ v, In v}

/-- A fair standalone execution obtained by dropping phase-B events. Its
input-specific output is available even when B itself does not terminate. -/
theorem existsRun {I : Set (∀ v, In v)} (comp : IsComposable A I) (hx : x ∈ I)
    (ρ : Run ((A.comp B).progs x) (compTag A B x)) (fair : IsFair ρ) :
    ∃ (α : Run (A.progs x) (stdTag _)) (y : ∀ v, O v), IsFair α ∧ α.Outputs y ∧
      (∀ t, ∃ n, Matches A B x (ρ.cfg t) (α.cfg n)) ∧ (∀ n, ∃ t, Matches A B x (ρ.cfg t) (α.cfg n)) := by
  have pureA := PureA.ofComposable comp hx ρ fair
  let proj := replay pureA
  let α := standalone proj fair pureA
  have hα : IsFair α := standFair proj fair pureA
  choose y hy using comp.1 x hx α hα
  refine ⟨α,y,hα,hy,?_,?_⟩
  · intro t; obtain ⟨n,_,hl,hu⟩ := PulseProjection.cover (events A B x ρ) (n := 0) (t := t) (Nat.zero_le _)
    have align : proj.state t = α.cfg n := PulseProjection.inBlock _ _ proj.silent hl hu
    exact ⟨n,align ▸ proj.matchesAt t⟩
  · intro n; exact ⟨_,proj.matchesAt _⟩

end EulerianLE.ComposableA
end

section
namespace EulerianLE.ComposableA
open Projected
variable {G : Network} {In O Z : G.V → Type} {A : Algorithm G.V G.deg In O} {B : Algorithm G.V G.deg O Z} {x : ∀ v, In v}

/-- The output carried by each B state is the standalone A output at that
node, even if another node is still executing A. -/
theorem handoffOutput {ρ : Run ((A.comp B).progs x) (compTag A B x)} {α : Run (A.progs x) (stdTag _)} {y : ∀ v, O v}
    (out : α.Outputs y) (matchAt : ∀ t, ∃ n, Matches A B x (ρ.cfg t) (α.cfg n))
    {t v} {b : Σ o, (B v o).State} (hs : (ρ.cfg t).status v = .running (.inr b)) : b.1 = y v := by
  obtain ⟨n,m⟩ := matchAt t
  have done := m.status v; rw [hs] at done; change (α.cfg n).status v = .completed b.1 at done
  obtain ⟨k,hk⟩ := out v
  have first := (QuietExit.frozen α (Nat.le_max_left n k) done).1
  have second := (QuietExit.frozen α (Nat.le_max_right n k) hk).1
  exact Status.completed.inj (first.symm.trans second)

theorem eventuallyPastA {ρ : Run ((A.comp B).progs x) (compTag A B x)} {α : Run (A.progs x) (stdTag _)} {y : ∀ v, O v}
    (out : α.Outputs y) (matchAt : ∀ n, ∃ t, Matches A B x (ρ.cfg t) (α.cfg n)) (v : G.V) :
    ∃ t, ¬ Front ((ρ.cfg t).status v) := by
  obtain ⟨n,done⟩ := out v; obtain ⟨t,m⟩ := matchAt n
  refine ⟨t,?_⟩; have status := m.status v; rw [done] at status
  cases h : (ρ.cfg t).status v with
  | asleep | completed => simp_all [Agrees,Front]
  | running s => cases s <;> simp_all [Agrees,Front]

end EulerianLE.ComposableA
end

section
namespace EulerianLE.ProjectB
open Projected
variable {G : Network} {In O Z : G.V → Type}
variable {A : Algorithm G.V G.deg In O} {B : Algorithm G.V G.deg O Z} {x : ∀ v, In v} {y : ∀ v, O v}

/-- Keep the B pulses and relabel them with the standalone tag. -/
def thin (q : List Phase) := (q.filter (· == Phase.second)).map fun _ => Phase.first

private theorem enough (q : List Phase) (n : ℕ) (len : n ≤ q.length) (h : Phase.first ∉ q.take n) : n ≤ (thin q).length := by
  induction n generalizing q with
  | zero => exact Nat.zero_le _
  | succ n ih => cases q with
    | nil => simp at len
    | cons a q => cases a with
      | first => simp at h
      | second => simp [thin] at h len ⊢; simpa [thin] using ih q len h

structure Matches (c : CC A B x) (b : Config G (B.progs y)) : Prop where
  status : ∀ v, projB (c.status v) = liftB (y v) (b.status v)
  flight : ∀ p, b.transit p = thin (c.transit p)
  queue : ∀ p, b.queue p = thin (c.queue p)

variable {ρ : Run ((A.comp B).progs x) (compTag A B x)}

theorem sameTest (pureB : PureB ρ) {t v o} {s : (B v o).State} {gs fl sc} {b : Config G (B.progs y)} (m : Matches (ρ.cfg t) b)
    (hs : (ρ.cfg t).status v = .running (.inr ⟨o,s⟩)) (hi : (B v o).step s = .test gs fl sc) :
    fireFrom (b.lens v) gs 0 = fireFrom ((ρ.cfg t).lens v) gs 0 := by
  apply GuardReplay.fireSame
  · intro i; change (b.queue ⟨v,i⟩).length ≤ _; rw [m.queue]; simpa [thin,Config.lens] using List.length_filter_le (· == Phase.second) ((ρ.cfg t).queue ⟨v,i⟩)
  · intro n g i hf; change _ ≤ (b.queue ⟨v,i⟩).length; rw [m.queue]; apply enough _ _ (PulseAccounting.firedLength hf)
    simpa only [Config.observed,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,hf] using pureB t v _ hs

theorem enabled (pureB : PureB ρ) {t b} (m : Matches (y := y) (ρ.cfg t) b) (v : G.V) (hb : b.enabled v = true) :
    (ρ.cfg t).enabled v = true ∧ ∃ s, (ρ.cfg t).status v = .running (.inr s) := by
  cases h : b.status v with
  | asleep | completed => simp [Config.enabled,h] at hb
  | running s =>
    have a := m.status v; rw [h] at a
    cases hc : (ρ.cfg t).status v with
    | completed | asleep => simp [hc,projB,liftB] at a
    | running st => cases st with
      | inl => simp [hc,projB,liftB] at a
      | inr bs =>
        rw [hc] at a; change Status.running bs = Status.running ⟨y v,s⟩ at a
        have eq := Status.running.inj a; subst bs; refine ⟨?_,_,rfl⟩
        cases hi : (B v (y v)).step s with
        | complete | tau | send => simp [Config.enabled,hc,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map]
        | test gs fl sc => have eq := sameTest pureB m hc hi
                           simpa [Config.enabled,hc,h,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,eq] using hb

/-- The virtual B wake at handoff is legal: an A instruction is executing
and therefore no already-started B node can be enabled at the same time. -/
theorem handoffQuiet (pureB : PureB ρ) {t b} (m : Matches (y := y) (ρ.cfg t) b) {v s} (h : (ρ.cfg t).status v = .running (.inl s))
    (act : (ρ.cfg t).enabled v = true) : b.Quiet := by
  intro w; cases hw : b.enabled w with
  | false => rfl
  | true => obtain ⟨e,bs,hs⟩ := enabled pureB m w hw; have eq := SchedulerGate.uniqueEnabled ρ t w v e act; subst w; rw [h] at hs; cases hs

end EulerianLE.ProjectB
end

section
namespace EulerianLE.ProjectB
open Projected (CC Front)
variable {G : Network} {In O Z : G.V → Type} {A : Algorithm G.V G.deg In O} {B : Algorithm G.V G.deg O Z} {x : ∀ v, In v} {y : ∀ v, O v}
private abbrev BC (B : Algorithm G.V G.deg O Z) (y : ∀ v, O v) := Config G (B.progs y)
variable {c : CC A B x} {b : BC B y}

def keep (c : CC A B x) : Option (Event G) → Option (Event G)
  | some (.op v) => match c.status v with
    | .running (.inr _) => some (.op v)
    | .running (.inl s) => match (A v (x v)).step s with | .complete _ => some (.wake v) | _ => none
    | _ => none
  | some (.deliver p) => match c.transit p with | .second :: _ => some (.deliver p) | _ => none
  | _ => none

private theorem setState (m : Matches c b) {v : G.V} {cs bs} (ok : projB cs = liftB (y v) bs) : Matches
    {c with status := Function.update c.status v cs} {b with status := Function.update b.status v bs} := by
  refine ⟨?_,m.flight,m.queue⟩; intro w; by_cases eq : w=v
  · subst w; simpa [Function.update] using ok
  · simpa [Function.update,eq] using m.status w

private theorem setFlight (m : Matches c b) (p : G.Port) (xs ys : List Phase) (eq : ys = thin xs) : Matches
    {c with transit := Function.update c.transit p xs} {b with transit := Function.update b.transit p ys} := by
  refine ⟨m.status,?_,m.queue⟩; intro q; by_cases h : q=p
  · subst q; simpa using eq
  · simpa [Function.update_of_ne h] using m.flight q

private theorem setQueue (m : Matches c b) (p : G.Port) (xs ys : List Phase) (eq : ys = thin xs) : Matches
    {c with queue := Function.update c.queue p xs} {b with queue := Function.update b.queue p ys} := by
  refine ⟨m.status,m.flight,?_⟩; intro q; by_cases h : q=p
  · subst q; simpa using eq
  · simpa [Function.update_of_ne h] using m.queue q

private theorem aState (m : Matches c b) {v} {s : (A v (x v)).State} (h : Front (c.status v)) :
    Matches {c with status := Function.update c.status v (.running (.inl s))} b := by
  have same := m.status v
  have empty : projB (c.status v) = .asleep := by cases hs : c.status v with
    | asleep => rfl
    | completed => simp [hs,Front] at h
    | running st => cases st <;> simp_all [Front,projB]
  refine ⟨?_,m.flight,m.queue⟩; intro w; by_cases hw : w = v
  · subst w; simp only [Function.update_self]; rw [empty] at same; exact same
  · simpa [Function.update,hw] using m.status w

private def StepOK (c' : CC A B x) (b : BC B y) : Option (Event G) → Prop
  | none => Matches c' b
  | some e => ∃ b', b.step (stdTag _) e = some b' ∧ Matches c' b'

variable {ρ : Run ((A.comp B).progs x) (compTag A B x)}
def InputsAgree (ρ : Run ((A.comp B).progs x) (compTag A B x)) (y : ∀ v, O v) := ∀ t v (o : O v) (s : (B v o).State),
  (ρ.cfg t).status v = .running (.inr ⟨o,s⟩) → o = y v

private theorem seenHead {P : ∀ v, NodeProg (G.deg v) (Z v)} {c : Config G P} {v gs n g i} (hf : fireFrom (c.lens v) gs 0 = some (n,g,i))
    {bad : Phase} (ban : bad ∉ (c.queue ⟨v,i⟩).take (max g.need 1)) : ∃ a tl, c.queue ⟨v,i⟩ = a::tl ∧ a ≠ bad := by
  have pos := PulseAccounting.firedLength hf; change _ ≤ (c.queue ⟨v,i⟩).length at pos
  cases eq : c.queue ⟨v,i⟩ with
  | nil => simp [eq] at pos
  | cons a tl => refine ⟨a,tl,rfl,?_⟩; rintro rfl; rw [eq] at ban; cases h : max g.need 1 with
                 | zero => omega
                 | succ k => simp [h] at ban

private theorem bOp (pureB : PureB ρ) (agree : InputsAgree ρ y) {t v o s} (m : Matches (ρ.cfg t) b)
    (hs : (ρ.cfg t).status v = .running (.inr ⟨o,s⟩)) {z} (step : (ρ.cfg t).step (compTag A B x) (.op v) = some z) :
    StepOK z b (some (.op v)) := by
  have input := agree t v o s hs; subst o
  have st := m.status v; rw [hs] at st
  have hb : b.status v = .running s := by cases h : b.status v with
    | asleep | completed => simp [projB,liftB,h] at st
    | running u => simp [projB,liftB,h] at st; congr; exact (Sigma.mk.inj st).2.symm |> eq_of_heq
  cases hi : (B v (y v)).step s with
  | tau n => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map] at step; subst z
             exact ⟨_,by simp [Config.step,hb,Algorithm.progs,hi],setState m (bs := .running n) rfl⟩
  | complete n => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map] at step; subst z
                  exact ⟨_,by simp [Config.step,hb,Algorithm.progs,hi],setState m (bs := .completed n) rfl⟩
  | send i n =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map] at step; subst z
    refine ⟨_,by simp [Config.step,hb,Algorithm.progs,hi]; rfl,?_⟩
    have upd := setFlight m (G.link ⟨v,i⟩) ((ρ.cfg t).transit (G.link ⟨v,i⟩) ++ [.second]) (b.transit (G.link ⟨v,i⟩) ++ [.first]) (by simp [m.flight,thin])
    have h := setState upd (cs := .running (.inr ⟨y v,n⟩)) (bs := .running n) rfl; exact ⟨h.status,h.flight,h.queue⟩
  | test gs fl sc =>
    have same := sameTest pureB m hs hi
    cases hf : fireFrom ((ρ.cfg t).lens v) gs 0 with
    | none => cases fl with
      | none => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,hf] at step
      | some n => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,hf] at step; subst z
                  exact ⟨_,by simp [Config.step,hb,Algorithm.progs,hi,same,hf],setState m (bs := .running n) rfl⟩
    | some tr =>
      obtain ⟨n,g,i⟩ := tr; cases take : g.take with
      | false => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,hf,take] at step; subst z
                 exact ⟨_,by simp [Config.step,hb,Algorithm.progs,hi,same,hf,take],setState m (bs := .running (sc n i)) rfl⟩
      | true =>
        have ban := pureB t v _ hs; simp only [Config.observed,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,Instr.map,hi,hf] at ban
        obtain ⟨a,tl,e,ne⟩ := seenHead hf ban
        cases a with
        | first => contradiction
        | second =>
          simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,Instr.map,hf,take] at step; subst z
          refine ⟨_,by simp [Config.step,hb,Algorithm.progs,hi,hf,same,take]; rfl,?_⟩
          have upd := setQueue m ⟨v,i⟩ ((ρ.cfg t).queue ⟨v,i⟩).tail (b.queue ⟨v,i⟩).tail (by simp [m.queue,e,thin])
          have h := setState upd (cs := .running (.inr ⟨y v,sc n i⟩)) (bs := .running (sc n i)) rfl; exact ⟨h.status,h.flight,h.queue⟩

private theorem aOp (pureA : PureA ρ) (pureB : PureB ρ) (agree : InputsAgree ρ y) {t v s} (m : Matches (ρ.cfg t) b)
    (hs : (ρ.cfg t).status v = .running (.inl s)) (ev : ρ.ev t = some (.op v)) :
    StepOK (ρ.cfg (t+1)) b (keep (ρ.cfg t) (some (.op v))) := by
  have step := ρ.next t; rw [ev] at step
  have front : Front ((ρ.cfg t).status v) := by simp [hs,Front]
  cases hi : (A v (x v)).step s with
  | tau n => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] at step; rw [←step]; simp only [keep,hs,hi,StepOK]; exact aState m front
  | send i n =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] at step; rw [←step]; simp only [keep,hs,hi,StepOK]
    have sm := aState (s := n) m front; refine ⟨sm.status,?_,m.queue⟩; intro q; by_cases eq : q = G.link ⟨v,i⟩
    · subst q; simpa [thin,compTag] using m.flight (G.link ⟨v,i⟩)
    · simpa [Function.update_of_ne eq] using m.flight q
  | complete o =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] at step
    have entered : (ρ.cfg (t+1)).status v = .running (.inr ⟨o,(B v o).init⟩) := by rw [←step]; apply Function.update_self
    have eq := agree (t+1) v o _ entered; subst o
    have enabled : (ρ.cfg t).enabled v = true := by simp [Config.enabled,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi]
    have quiet := handoffQuiet pureB m hs enabled
    have st := m.status v; rw [hs] at st
    have hb : b.status v = .asleep := by cases h : b.status v <;> simp [h,projB,liftB] at st ⊢
    rw [←step]; simp only [keep,hs,hi,StepOK]; refine ⟨_,by simp [Config.step,hb,quiet]; rfl,?_⟩
    exact setState m (bs := .running (B v (y v)).init) rfl
  | test gs fl sc =>
    simp only [keep,hs,hi,StepOK]; cases hf : fireFrom ((ρ.cfg t).lens v) gs 0 with
    | none => cases fl with
      | none => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] at step
      | some n => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] at step; rw [←step]; exact aState m front
    | some tr => obtain ⟨n,g,i⟩ := tr; cases take : g.take with
      | false => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf,take] at step; rw [←step]; exact aState m front
      | true => have ban := pureA t v _ hs; simp only [Config.observed,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] at ban
                obtain ⟨a,tl,e,ne⟩ := seenHead hf ban
                cases a with
                | second => contradiction
                | first =>
                  simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf,take] at step; rw [←step]
                  have sm := aState (s := sc n i) m front; refine ⟨sm.status,m.flight,?_⟩; intro q; by_cases eq : q = ⟨v,i⟩
                  · subst q; simp [m.queue,e,thin]
                  · simpa [Function.update_of_ne eq] using m.queue q

private theorem deliver (pureB : PureB ρ) {t} (m : Matches (ρ.cfg t) b) (p : G.Port) {z} (step : (ρ.cfg t).step (compTag A B x) (.deliver p) = some z) :
    StepOK z b (keep (ρ.cfg t) (some (.deliver p))) := by
  cases hh : (ρ.cfg t).transit p with
  | nil => simp [Config.step,hh] at step
  | cons a tl =>
    simp [Config.step,hh] at step; obtain ⟨quiet,rfl⟩ := step
    have hb : b.Quiet := by intro v; cases h : b.enabled v with
                            | false => rfl
                            | true => have bad := (enabled pureB m v h).1; simp [quiet v] at bad
    cases a with
    | second =>
      have ht := m.flight p; rw [hh] at ht
      change b.transit p = .first :: thin tl at ht
      simp only [keep,hh,StepOK]; refine ⟨_,by simp [Config.step,ht,hb]; rfl,?_⟩
      exact setFlight (setQueue m p _ _ (by simp [m.queue,thin])) p _ _ rfl
    | first =>
      simp only [keep,hh,StepOK]; refine ⟨m.status,?_,?_⟩ <;> intro q <;> by_cases eq : q = p
      · subst q; simpa [hh,thin] using m.flight p
      · simpa [Function.update_of_ne eq] using m.flight q
      · subst q; simpa [thin] using m.queue p
      · simpa [Function.update_of_ne eq] using m.queue q

private theorem each (pa : PureA ρ) (pb : PureB ρ) (agree : InputsAgree ρ y) {t} (m : Matches (ρ.cfg t) b) :
    StepOK (ρ.cfg (t+1)) b (keep (ρ.cfg t) (ρ.ev t)) := by
  have step := ρ.next t
  cases ev : ρ.ev t with
  | none => rw [ev] at step; simpa [keep,StepOK,step.1] using m
  | some e => rw [ev] at step; cases e with
    | deliver p => exact deliver pb m p step
    | op v => cases hs : (ρ.cfg t).status v with
      | asleep | completed => simp [Config.step,hs] at step
      | running st => cases st with
        | inl => exact aOp pa pb agree m hs ev
        | inr bs => obtain ⟨o,s⟩ := bs; simpa only [keep,hs] using bOp pb agree m hs step
    | wake v => cases hs : (ρ.cfg t).status v <;> simp [Config.step,hs] at step
                obtain ⟨_,h⟩ := step; rw [←h]; exact aState m (by simp [hs,Front])

def simulate (ρ : Run ((A.comp B).progs x) (compTag A B x)) (y : ∀ v, O v) : ℕ → Config G (B.progs y)
  | 0 => Config.init _
  | t+1 => let b := simulate ρ y t; match keep (ρ.cfg t) (ρ.ev t) with
           | none => b
           | some e => (b.step (stdTag _) e).getD b

theorem replay (pa : PureA ρ) (pb : PureB ρ) (agree : InputsAgree ρ y) (t : ℕ) :
    Matches (ρ.cfg t) (simulate ρ y t) ∧ ∀ e, keep (ρ.cfg t) (ρ.ev t) = some e →
      (simulate ρ y t).step (stdTag _) e = some (simulate ρ y (t+1)) := by
  have inv (n : ℕ) : Matches (ρ.cfg n) (simulate ρ y n) := by
    induction n with
    | zero => rw [ρ.start]; exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    | succ n ih => have ok := each pa pb agree ih; cases h : keep (ρ.cfg n) (ρ.ev n) with
                   | none => rw [h] at ok; simp only [simulate,h]; exact ok
                   | some e => rw [h] at ok; obtain ⟨b',eq,hm⟩ := ok; simpa [simulate,h,eq] using hm
  refine ⟨inv t,?_⟩; intro e h; have ok := each pa pb agree (inv t); rw [h] at ok; obtain ⟨b',eq,_⟩ := ok; simp [simulate,h,eq]

end EulerianLE.ProjectB
end

section
namespace EulerianLE.ProjectB
variable {G : Network} {In O Z : G.V → Type} {A : Algorithm G.V G.deg In O} {B : Algorithm G.V G.deg O Z} {x : ∀ v, In v} {y : ∀ v, O v}
variable {ρ : Run ((A.comp B).progs x) (compTag A B x)}
abbrev events (ρ : Run ((A.comp B).progs x) (compTag A B x)) (t : ℕ) := keep (ρ.cfg t) (ρ.ev t)

def Past (ρ : Run ((A.comp B).progs x) (compTag A B x)) := ∀ v, ∃ t, ¬ Projected.Front ((ρ.cfg t).status v)

private theorem silent (t : ℕ) (h : events ρ t = none) : simulate ρ y (t+1) = simulate ρ y t := by unfold events at h; simp [simulate,h]

variable (pa : PureA ρ) (pb : PureB ρ) (agree : InputsAgree ρ y)
include pa pb agree

private theorem awakened (past : Past ρ) (v : G.V) : ∃ t, (simulate ρ y t).status v ≠ .asleep := by
  obtain ⟨t,ht⟩ := past v; refine ⟨t,?_⟩; intro h
  have eq := (replay pa pb agree t).1.status v; rw [h] at eq
  cases hs : (ρ.cfg t).status v with
  | asleep => simp [hs,Projected.Front] at ht
  | completed => simp [hs,projB,liftB] at eq
  | running st => cases st <;> simp_all [Projected.Front,projB,liftB]

private theorem respond (fair : IsFair ρ) (t : ℕ) (p : G.Port) (h : (simulate ρ y t).transit p ≠ []) :
    ∃ k, t ≤ k ∧ events ρ k = some (.deliver p) := by
  have f := (replay pa pb agree t).1.flight p
  have mem : Phase.second ∈ (ρ.cfg t).transit p := by
    by_contra hn; apply h; rw [f]; have empty : (((ρ.cfg t).transit p).filter (· == Phase.second)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr; intro a ha; simp at ha; exact hn (ha.2 ▸ ha.1)
    simp [thin,empty]
  obtain ⟨k,hk,he,tl,ht⟩ := FairFIFO.taggedDelivery ρ fair t p .second mem
  exact ⟨k,hk,by simp [events,keep,he,ht]⟩

private theorem terminal (past : Past ρ) (fair : IsFair ρ) (t : ℕ) (tail : ∀ k, t ≤ k → events ρ k = none) (e : Event G) :
    (simulate ρ y t).step (stdTag _) e = none := by
  cases e with
  | wake v =>
    obtain ⟨u,awake⟩ := awakened pa pb agree past v
    have persists (n : ℕ) : (simulate ρ y (u+n)).status v ≠ .asleep := by
      induction n with
      | zero => exact awake
      | succ n ih => cases h : events ρ (u+n) with
        | none => rw [Nat.add_succ,silent _ h]; exact ih
        | some ev => exact fun ha => ih (((FairFIFO.asleepStep ev ((replay pa pb agree _).2 ev h) v).mp ha).1)
    have frozen (n : ℕ) : simulate ρ y (t+n) = simulate ρ y t := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.add_succ,silent _ (tail _ (by omega)),ih]
    have h := persists t; rw [Nat.add_comm u t,frozen] at h
    cases st : (simulate ρ y t).status v <;> simp_all [Config.step]
  | deliver p => by_cases h : (simulate ρ y t).transit p = []
                 · simp [Config.step,h]
                 · obtain ⟨k,hk,he⟩ := respond pa pb agree fair t p h; rw [tail k hk] at he; contradiction
  | op v => by_cases h : (simulate ρ y t).enabled v = true
            · obtain ⟨hc,s,hs⟩ := enabled pb (replay pa pb agree t).1 v h
              have he := SchedulerGate.nextOp ρ t v hc; have := tail t le_rfl; simp [events,keep,hs,he] at this
            · have hp := SchedulerGate.opPossible (tag := stdTag _) (c := simulate ρ y t) v
              cases eq : (simulate ρ y t).step (stdTag _) (.op v) <;> simp_all

noncomputable def standalone (past : Past ρ) (fair : IsFair ρ) : Run (B.progs y) (stdTag _) where
  cfg n := simulate ρ y (PulseProjection.start (events ρ) n)
  ev := PulseProjection.kept (events ρ)
  start := rfl
  next t := by
    have h := PulseProjection.runNext (events ρ) (simulate ρ y) silent (fun c => c.step (stdTag _)) (fun n => (replay pa pb agree n).2) (terminal pa pb agree past fair) t
    cases he : PulseProjection.kept (events ρ) t <;> simpa only [he] using h

theorem standFair (past : Past ρ) (fair : IsFair ρ) : IsFair (standalone pa pb agree past fair) := by
  constructor
  · intro v; exact PulseProjection.visits (events ρ) _ silent (fun b => b.status v ≠ .asleep) (awakened pa pb agree past v)
  · intro t p h; exact PulseProjection.responds (events ρ) (simulate ρ y) (fun b => b.transit p ≠ []) (.deliver p) (fun u => respond pa pb agree fair u p) t h

end EulerianLE.ProjectB
end

section
namespace EulerianLE.CompositionClosure
variable {G : Network} {I X Y Z : G.V → Type}
variable {A : Algorithm G.V G.deg I X} {B : Algorithm G.V G.deg X Y} {C : Algorithm G.V G.deg Y Z} {x : ∀ v, I v} {y : ∀ v, X v}
variable {σ : Run ((A.comp (B.comp C)).progs x) (compTag A (B.comp C) x)}
variable (pa : PureA σ) (pb : PureB σ) (agree : ProjectB.InputsAgree σ y)

include pa pb agree in
theorem suffixValid : RetagStream.Valid (ProjectB.events σ) (ProjectB.simulate σ y) (stdTag _) where
  start := rfl
  move t := (ProjectB.replay pa pb agree t).2
  still t h := by unfold ProjectB.events at h; simp [ProjectB.simulate,h]

abbrev suffixState (σ : Run ((A.comp (B.comp C)).progs x) (compTag A (B.comp C) x)) (y : ∀ v, X v) :=
  RetagStream.state (ProjectB.events σ) (compTag B C y)

include pa pb agree

theorem suffixMove (t : ℕ) (e : Event G) (he : ProjectB.events σ t = some e) :
    (suffixState σ y t).step (compTag B C y) e = some (suffixState σ y (t+1)) :=
  RetagStream.move _ _ _ (suffixValid pa pb agree) t e he

theorem suffixStatus (t : ℕ) : (suffixState σ y t).status = (ProjectB.simulate σ y t).status := by
  have eq := RetagStream.aligned _ _ (compTag B C y) (suffixValid pa pb agree) t
  have h := congrArg (fun c : Config G ((B.comp C).progs y) => c.status) eq; exact h

/-- Every suffix configuration, with detailed B/C pulse labels, occurs in the
one fair tagged suffix run to which composability of B applies. -/
theorem suffixVisit (past : ProjectB.Past σ) (fair : IsFair σ) :
    ∃ β : Run ((B.comp C).progs y) (compTag B C y), IsFair β ∧ ∀ t, ∃ n, suffixState σ y t = β.cfg n := by
  let E := ProjectB.events σ; let β₀ := ProjectB.standalone pa pb agree past fair
  refine ⟨RunRetag.run β₀ _, RunRetag.fair _ _ (ProjectB.standFair pa pb agree past fair),?_⟩
  intro t; obtain ⟨n,_,hl,hu⟩ := PulseProjection.cover E (n := 0) (t := t) (Nat.zero_le _)
  have silent (j : ℕ) (h : E j = none) : suffixState σ y (j+1) = suffixState σ y j := by
    change ProjectB.events σ j = none at h; simp [suffixState,RetagStream.state,h]
  exact ⟨n,(PulseProjection.inBlock E _ silent hl hu).trans (RetagStream.compressed E _ β₀ rfl n)⟩

end EulerianLE.CompositionClosure
end

section
namespace EulerianLE.BufferEffect
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)}

/-- Forget control-state changes and counters, but keep ordered pulse labels. -/
structure Buffers (G : Network) where
  flight : G.Port → List Phase
  queue : G.Port → List Phase

def buffers (c : Config G P) : Buffers G := ⟨c.transit,c.queue⟩

inductive Effect (G : Network)
  | hold
  | send (dst : G.Port) (label : Phase)
  | deliver (p : G.Port)
  | consume (p : G.Port)

def applyEffect (buf : Buffers G) : Effect G → Buffers G
  | .hold => buf
  | .send p a => {buf with flight := Function.update buf.flight p (buf.flight p ++ [a])}
  | .consume p => {buf with queue := Function.update buf.queue p (buf.queue p).tail}
  | .deliver p => match buf.flight p with
    | [] => buf
    | a :: tl => ⟨Function.update buf.flight p tl, Function.update buf.queue p (buf.queue p ++ [a])⟩

def effect (tag : Tag P) (c : Config G P) : Option (Event G) → Effect G
  | some (.deliver p) => .deliver p
  | some (.op v) => match c.status v with
    | .running s => match (P v).step s with
      | .send i _ => .send (G.link ⟨v,i⟩) (tag v s)
      | .test gs _ _ => match fireFrom (c.lens v) gs 0 with
        | some (_,g,i) => if g.take then .consume ⟨v,i⟩ else .hold
        | none => .hold
      | _ => .hold
    | _ => .hold
  | _ => .hold

theorem step {tag : Tag P} {c z : Config G P} {e} (leg : c.step tag e = some z) :
    buffers z = applyEffect (buffers c) (effect tag c (some e)) := by
  cases e with
  | wake v => cases hs : c.status v <;> simp [Config.step,hs] at leg
              obtain ⟨_,rfl⟩ := leg; rfl
  | deliver p => cases h : c.transit p with
    | nil => simp [Config.step,h] at leg
    | cons a tl => simp [Config.step,h] at leg; obtain ⟨_,rfl⟩ := leg; simp [buffers,applyEffect,effect,h]
  | op v => cases hs : c.status v with
    | asleep | completed => simp [Config.step,hs] at leg
    | running s => cases hi : (P v).step s with
      | send | tau | complete => simp [Config.step,hs,hi] at leg; subst z; simp [buffers,applyEffect,effect,hs,hi]
      | test gs fl sc => cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl <;> simp [Config.step,hs,hi,hf] at leg; subst z; simp [buffers,applyEffect,effect,hs,hi,hf]
        | some a => obtain ⟨n,g,i⟩ := a; cases ht : g.take <;> simp [Config.step,hs,hi,hf,ht] at leg <;> subst z <;> simp [buffers,applyEffect,effect,hs,hi,hf,ht]

theorem next {tag : Tag P} (ρ : Run P tag) (t : ℕ) : buffers (ρ.cfg (t+1)) = applyEffect (buffers (ρ.cfg t)) (effect tag (ρ.cfg t) (ρ.ev t)) := by
  have h := ρ.next t; cases ev : ρ.ev t with
  | none => rw [ev] at h; rw [h.1]; rfl
  | some e => rw [ev] at h; exact step h

end EulerianLE.BufferEffect
end

section
namespace EulerianLE.ThreePhaseFIFO

/-- Three views of one FIFO: AB|C, A|BC, and B|C after removing all A pulses. -/
inductive Views : List Phase → List Phase → List Phase → Prop
  | nil : Views [] [] []
  | fromA {l r b : List Phase} : Views l r b → Views (.first :: l) (.first :: r) b
  | fromB {l r b : List Phase} : Views l r b → Views (.first :: l) (.second :: r) (.first :: b)
  | fromC {l r b : List Phase} : Views l r b → Views (.second :: l) (.second :: r) (.second :: b)

theorem Views.append {l r b x y z} (h : Views l r b) (k : Views x y z) : Views (l++x) (r++y) (b++z) := by
  induction h with
  | nil => exact k
  | fromA _ ih => exact .fromA ih
  | fromB _ ih => exact .fromB ih
  | fromC _ ih => exact .fromC ih

/-- Pop the same physical pulse from the two global views. A projected
channel stutters on A deliveries and exposes exactly the original head on BC. -/
theorem Views.pop {i j l r b} (h : Views (i::l) (j::r) b) :
    match j with
    | .first => i = .first ∧ Views l r b
    | .second => ∃ tail, b = i::tail ∧ Views l r tail := by
  cases h with
  | fromA h => exact ⟨rfl,h⟩
  | fromB h | fromC h => exact ⟨_,rfl,h⟩

/-- An observer in A cannot see a C pulse: A's isolation from the entire
suffix BC already rules it out. -/
theorem Views.inA {l r b} (h : Views l r b) (n : ℕ) (pure : Phase.second ∉ r.take n) : Phase.second ∉ l.take n := by
  induction h generalizing n with
  | nil => simp
  | fromA _ ih => cases n <;> simp_all
  | fromB _ ih => cases n <;> simp_all
  | fromC _ ih => cases n <;> simp_all

/-- In B or C an observed prefix with no A survives filtering in exactly
the same order, with the labels needed by the outer AB|C execution. -/
theorem Views.inBC {l r b} (h : Views l r b) (n : ℕ) (pure : Phase.first ∉ r.take n) : l.take n = b.take n := by
  induction h generalizing n with
  | nil => rfl
  | fromA _ ih => cases n <;> simp_all
  | fromB _ ih => cases n <;> simp_all
  | fromC _ ih => cases n <;> simp_all

theorem Views.outerLengths {l r b} (h : Views l r b) : l.length = r.length := by
  induction h <;> simp_all

/-- The queue invariant implies the exclusion for an actual successful test,
not just for lists of pulses considered apart from the executing program. -/
theorem observedInA {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)}
    {left right : Config G P} {v : G.V} (st : left.status v = right.status v)
    (qs : ∀ i : Fin (G.deg v), ∃ bs, Views (left.queue ⟨v,i⟩) (right.queue ⟨v,i⟩) bs)
    (pure : Phase.second ∉ right.observed v) : Phase.second ∉ left.observed v := by
  have lens : left.lens v = right.lens v := funext fun i => (qs i).choose_spec.outerLengths
  cases hs : right.status v with
  | asleep | completed => simp [Config.observed,st,hs]
  | running s => cases hi : (P v).step s with
    | send | tau | complete => simp [Config.observed,st,hs,hi]
    | test gs fl sc => cases hf : fireFrom (right.lens v) gs 0 with
      | none => simp [Config.observed,st,hs,hi,lens,hf]
      | some a => obtain ⟨n,g,i⟩ := a
                  simp only [Config.observed,st,hs,hi,lens,hf] at pure ⊢
                  exact (qs i).choose_spec.inA _ pure

end EulerianLE.ThreePhaseFIFO
end

section
namespace EulerianLE.ThreePhaseFIFO
open BufferEffect
variable {G : Network}

structure Related (l r b : Buffers G) : Prop where
  flight : ∀ p, Views (l.flight p) (r.flight p) (b.flight p)
  queue : ∀ p, Views (l.queue p) (r.queue p) (b.queue p)

private theorem update {l r b : G.Port → List Phase} {p : G.Port} {ls rs bs}
    (old : ∀ q, Views (l q) (r q) (b q)) (fresh : Views ls rs bs) (q : G.Port) :
    Views (Function.update l p ls q) (Function.update r p rs q) (Function.update b p bs q) := by
  by_cases eq : q=p
  · subst q; simpa only [Function.update_self] using fresh
  · simpa only [Function.update_of_ne eq] using old q

variable {l r b : Buffers G} (h : Related l r b)

include h in
theorem sendA (p : G.Port) : Related (applyEffect l (.send p .first)) (applyEffect r (.send p .first)) b := by
  refine ⟨?_,h.queue⟩; intro q; by_cases eq : q=p
  · subst q; simpa [applyEffect] using (h.flight p).append (Views.fromA Views.nil)
  · simpa [applyEffect,Function.update_of_ne eq] using h.flight q

include h in
theorem sendBC (p : G.Port) (a : Phase) : Related (applyEffect l (.send p a)) (applyEffect r (.send p .second)) (applyEffect b (.send p a)) := by
  refine ⟨?_,h.queue⟩; apply update h.flight; cases a with
  | first => exact (h.flight p).append (.fromB .nil)
  | second => exact (h.flight p).append (.fromC .nil)

private theorem tailA {ls rs bs} (h : Views ls (.first::rs) bs) : Views ls.tail rs bs := by cases h <;> assumption

private theorem tailBC {ls rs bs} (h : Views ls (.second::rs) bs) : Views ls.tail rs bs.tail := by cases h <;> assumption

include h in
theorem takeA (p : G.Port) (tl : List Phase) (head : r.queue p = .first::tl) : Related (applyEffect l (.consume p)) (applyEffect r (.consume p)) b := by
  refine ⟨h.flight,?_⟩; intro q; by_cases eq : q=p
  · subst q; have inv := h.queue p; rw [head] at inv; simpa [applyEffect,head] using tailA inv
  · simpa [applyEffect,Function.update_of_ne eq] using h.queue q

include h in
theorem takeBC (p : G.Port) (tl : List Phase) (head : r.queue p = .second::tl) : Related (applyEffect l (.consume p)) (applyEffect r (.consume p)) (applyEffect b (.consume p)) := by
  refine ⟨h.flight,?_⟩; apply update h.queue; have inv := h.queue p; rw [head] at inv ⊢; exact tailBC inv

private theorem headA {ls rs bs} (h : Views ls (.first::rs) bs) : ∃ tl, ls = .first::tl ∧ Views tl rs bs := by
  cases h with | fromA ih => exact ⟨_,rfl,ih⟩

private theorem headBC {ls rs bs} (h : Views ls (.second::rs) bs) : ∃ a tl tb, ls = a::tl ∧ bs = a::tb ∧ Views tl rs tb := by
  cases h with
  | fromB ih | fromC ih => exact ⟨_,_,_,rfl,rfl,ih⟩

include h in
theorem deliverA (p : G.Port) (tl : List Phase) (head : r.flight p = .first::tl) : Related (applyEffect l (.deliver p)) (applyEffect r (.deliver p)) b := by
  have inv := h.flight p; rw [head] at inv; obtain ⟨ls,hl,tail⟩ := headA inv
  constructor <;> intro q <;> by_cases eq : q=p
  · subst q; simpa [applyEffect,head,hl] using tail
  · simpa [applyEffect,head,hl,Function.update_of_ne eq] using h.flight q
  · subst q; simpa [applyEffect,head,hl] using (h.queue p).append (.fromA .nil)
  · simpa [applyEffect,head,hl,Function.update_of_ne eq] using h.queue q

include h in
theorem deliverBC (p : G.Port) (tl : List Phase) (head : r.flight p = .second::tl) : Related (applyEffect l (.deliver p)) (applyEffect r (.deliver p)) (applyEffect b (.deliver p)) := by
  have inv := h.flight p; rw [head] at inv; obtain ⟨a,ls,bs,hl,hb,tail⟩ := headBC inv
  simp only [applyEffect,head,hl,hb]; constructor
  · exact update h.flight tail
  · apply update h.queue; cases a with
    | first => exact (h.queue p).append (.fromB .nil)
    | second => exact (h.queue p).append (.fromC .nil)

end EulerianLE.ThreePhaseFIFO
end

section
namespace EulerianLE.ThreePhaseFIFO

variable {d : ℕ}
private def lens (q : Fin d → List Phase) (i : Fin d) := (q i).length

def readGuard (q : Fin d → List Phase) (gs : List (Guard d)) : List Phase :=
  match fireFrom (lens q) gs 0 with
  | none => []
  | some (_,g,i) => (q i).take (max g.need 1)

private theorem shorter {l r b} (h : Views l r b) : b.length ≤ r.length := by
  induction h <;> simp_all <;> omega

/-- Filtering out A pulses cannot make a previously losing guard win. If the
winning prefix contains no A, it remains available at the same port. This
preserves not only the chosen branch but its full list of B/C labels. -/
theorem readInBC (l r b : Fin d → List Phase) (qs : ∀ i, Views (l i) (r i) (b i))
    (gs : List (Guard d)) (pure : Phase.first ∉ readGuard r gs) :
    fireFrom (lens b) gs 0 = fireFrom (lens r) gs 0 ∧ readGuard l gs = readGuard b gs := by
  have eq : lens l = lens r := funext fun i => (qs i).outerLengths
  have same := GuardReplay.fireSame (full := lens r) (thin := lens b) gs 0 (fun i => shorter (qs i)) (by
    intro n g i hf
    have hlen : max g.need 1 ≤ (l i).length := by rw [(qs i).outerLengths]; exact PulseAccounting.firedLength hf
    have keep := (qs i).inBC (max g.need 1) (by simpa [readGuard,hf] using pure)
    have len := congrArg List.length keep; simp only [List.length_take, Nat.min_eq_left hlen] at len
    change max g.need 1 ≤ (b i).length; omega)
  refine ⟨same,?_⟩; unfold readGuard; rw [eq,same]
  cases h : fireFrom (lens r) gs 0 with
  | none => rfl
  | some a => obtain ⟨n,g,i⟩ := a; exact (qs i).inBC _ (by simpa [readGuard,h] using pure)

end EulerianLE.ThreePhaseFIFO
end

section
namespace EulerianLE.CompositionClosure
open BufferEffect ThreePhaseFIFO
variable {G : Network} {I X Y Z : G.V → Type} {A : Algorithm G.V G.deg I X} {B : Algorithm G.V G.deg X Y} {C : Algorithm G.V G.deg Y Z} {x : ∀ v, I v} {y : ∀ v, X v}

abbrev outerTag (A : Algorithm G.V G.deg I X) (B : Algorithm G.V G.deg X Y) (C : Algorithm G.V G.deg Y Z) (x : ∀ v, I v) : Tag ((A.comp (B.comp C)).progs x) :=
  fun v s => compTag (A.comp B) C x v ((forget A B C x).state v s)

private theorem hold (buf : Buffers G) : applyEffect buf .hold = buf := rfl
attribute [local simp] hold

theorem observedTest {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {c : Config G P} {v s gs fl sc}
    (hs : c.status v = .running s) (hi : (P v).step s = .test gs fl sc) :
    c.observed v = readGuard (fun i => c.queue ⟨v,i⟩) gs := by
  unfold readGuard
  split <;> rename_i hf
  · change fireFrom (c.lens v) gs 0 = none at hf
    simp [Config.observed,hs,hi,hf]
  · change fireFrom (c.lens v) gs 0 = some _ at hf
    simp [Config.observed,hs,hi,hf]

private theorem firstOfPure {xs : List Phase} {k : ℕ} (lengthOK : k ≤ xs.length) (pos : 0 < k) (bad : Phase) (pure : bad ∉ xs.take k) : ∃ head tl, xs = head::tl ∧ head ≠ bad := by
  cases xs with
  | nil => simp at lengthOK; omega
  | cons a tl => refine ⟨a,tl,rfl,?_⟩; intro eq; subst a; cases k <;> simp_all

variable {l r : Config G ((A.comp (B.comp C)).progs x)} {b : Config G ((B.comp C).progs y)}

private def Good (l r : Config G ((A.comp (B.comp C)).progs x)) (b : Config G ((B.comp C).progs y)) (ev : Option (Event G)) :=
  Related (applyEffect (buffers l) (effect (outerTag A B C x) l ev))
    (applyEffect (buffers r) (effect (compTag A (B.comp C) x) r ev))
    (applyEffect (buffers b) (effect (compTag B C y) b (ProjectB.keep r ev)))

private theorem opA (inv : Related (buffers l) (buffers r) (buffers b)) {v s}
    (hs : r.status v = .running (.inl s)) (hl : l.status v = r.status v) (pure : Phase.second ∉ r.observed v) :
    Good l r b (some (.op v)) := by
  have lens : l.lens v = r.lens v := funext fun i => (inv.queue ⟨v,i⟩).outerLengths
  cases hi : (A v (x v)).step s with
  | send i n => simpa [Good,effect,ProjectB.keep,hl,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,outerTag,forget,Reassociate.forget,compTag] using sendA inv (G.link ⟨v,i⟩)
  | tau | complete => simpa [Good,effect,ProjectB.keep,hl,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] using inv
  | test gs fl sc =>
    cases hf : fireFrom (r.lens v) gs 0 with
    | none => simpa [Good,effect,ProjectB.keep,hl,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,lens,hf] using inv
    | some a => obtain ⟨n,g,i⟩ := a; cases ht : g.take with
      | false => simpa [Good,effect,ProjectB.keep,hl,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,lens,hf,ht] using inv
      | true => have ban : Phase.second ∉ (r.queue ⟨v,i⟩).take (max g.need 1) := by simpa [Config.observed,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] using pure
                obtain ⟨a,tl,ha,ne⟩ := firstOfPure (PulseAccounting.firedLength hf : max g.need 1 ≤ (r.queue ⟨v,i⟩).length) (by omega) .second ban
                cases a with
                | second => contradiction
                | first => simpa [Good,effect,ProjectB.keep,hl,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,lens,hf,ht] using takeA inv ⟨v,i⟩ tl ha

private theorem opBC (inv : Related (buffers l) (buffers r) (buffers b)) {v s}
    (hs : r.status v = .running (.inr ⟨y v,s⟩)) (hb : b.status v = .running s) (hl : l.status v = r.status v) (pure : Phase.first ∉ r.observed v) :
    Good l r b (some (.op v)) := by
  have lens : l.lens v = r.lens v := funext fun i => (inv.queue ⟨v,i⟩).outerLengths
  have ins : ((A.comp (B.comp C)).progs x v).step (.inr ⟨y v,s⟩) = (((B.comp C).progs y v).step s).map (fun n => .inr ⟨y v,n⟩) := rfl
  have tags : outerTag A B C x v (.inr ⟨y v,s⟩) = compTag B C y v s := by cases s <;> rfl
  cases hi : ((B.comp C).progs y v).step s with
  | send i n => simpa [Good,effect,ProjectB.keep,hl,hs,hb,ins,hi,Instr.map,tags,compTag] using sendBC inv (G.link ⟨v,i⟩) (compTag B C y v s)
  | tau | complete => simpa [Good,effect,ProjectB.keep,hl,hs,hb,ins,hi,Instr.map] using inv
  | test gs fl sc =>
    have mapped := ins; rw [hi] at mapped; simp only [Instr.map] at mapped
    have ban : Phase.first ∉ readGuard (fun i => r.queue ⟨v,i⟩) gs := by rw [←observedTest hs mapped]; exact pure
    have same := (readInBC (fun i => l.queue ⟨v,i⟩) (fun i => r.queue ⟨v,i⟩) (fun i => b.queue ⟨v,i⟩) (fun i => inv.queue ⟨v,i⟩) gs ban).1
    change fireFrom (b.lens v) gs 0 = fireFrom (r.lens v) gs 0 at same
    cases hf : fireFrom (r.lens v) gs 0 with
    | none => simpa [Good,effect,ProjectB.keep,hl,hs,hb,ins,hi,Instr.map,lens,same,hf] using inv
    | some a => obtain ⟨n,g,i⟩ := a; cases ht : g.take with
      | false => simpa [Good,effect,ProjectB.keep,hl,hs,hb,ins,hi,Instr.map,lens,same,hf,ht] using inv
      | true => have no : Phase.first ∉ (r.queue ⟨v,i⟩).take (max g.need 1) := by simpa only [Config.observed,hs,ins,hi,Instr.map,hf] using pure
                obtain ⟨a,tl,ha,ne⟩ := firstOfPure (PulseAccounting.firedLength hf : max g.need 1 ≤ (r.queue ⟨v,i⟩).length) (by omega) .first no
                cases a with
                | first => contradiction
                | second => simpa [Good,effect,ProjectB.keep,hl,hs,hb,ins,hi,Instr.map,lens,same,hf,ht] using takeBC inv ⟨v,i⟩ tl ha

theorem preserve (inv : Related (buffers l) (buffers r) (buffers b)) (ev : Option (Event G))
    (status : ∀ v, l.status v = r.status v) (matchB : ∀ v, projB (r.status v) = liftB (y v) (b.status v))
    (pa : ∀ v s, r.status v = .running (.inl s) → Phase.second ∉ r.observed v)
    (pb : ∀ v s, r.status v = .running (.inr s) → Phase.first ∉ r.observed v) : Good l r b ev := by
  cases ev with
  | none => exact inv
  | some e => cases e with
    | wake => exact inv
    | deliver p => cases h : r.transit p with
      | nil => have len := (inv.flight p).outerLengths; change (l.transit p).length = (r.transit p).length at len
               have hl : l.transit p = [] := by simpa [h] using len
               simpa [Good,effect,ProjectB.keep,h,applyEffect,buffers,hl] using inv
      | cons a tl => cases a with
        | first => simpa only [Good,effect,ProjectB.keep,h,hold] using deliverA inv p tl h
        | second => simpa only [Good,effect,ProjectB.keep,h] using deliverBC inv p tl h
    | op v => cases hs : r.status v with
      | asleep | completed => simpa [Good,effect,ProjectB.keep,status v,hs] using inv
      | running st => cases st with
        | inl s => exact opA inv hs (status v) (pa v _ hs)
        | inr p => obtain ⟨o,s⟩ := p; have eq := matchB v; rw [hs] at eq
                   cases hb : b.status v with
                   | asleep | completed => simp [projB,liftB,hb] at eq
                   | running u => rw [hb] at eq
                                  have he : (⟨o,s⟩ : Σ a, ((B.comp C) v a).State) = ⟨y v,u⟩ := Status.running.inj eq
                                  have ho := (Sigma.mk.inj he).1; subst o
                                  have hu := eq_of_heq (Sigma.mk.inj he).2; subst u
                                  exact opBC inv hs hb (status v) (pb v _ hs)

end EulerianLE.CompositionClosure
end

section
namespace EulerianLE.ComposableA
open Projected
variable {G : Network} {In O Z : G.V → Type} {A : Algorithm G.V G.deg In O} {B : Algorithm G.V G.deg O Z} {x : ∀ v, In v}
variable {ρ : Run ((A.comp B).progs x) (compTag A B x)}

private theorem opView (pureA : PureA ρ) {a : AC A x} {t v s} (m : Matches A B x (ρ.cfg t) a)
    (hs : (ρ.cfg t).status v = .running (.inl s)) (ev : ρ.ev t = some (.op v)) :
    (∃ s', (ρ.cfg (t+1)).status v = .running (.inl s') ∧ a.act v = (ρ.cfg t).act v) ∨
    (∃ b, (ρ.cfg (t+1)).status v = .running (.inr b) ∧ a.act v = some .complete) := by
  have step := ρ.next t; rw [ev] at step
  have ha := m.status v; rw [hs] at ha; change a.status v = .running s at ha
  have lens : a.lens v = fun i => (firsts ((ρ.cfg t).queue ⟨v,i⟩)).length :=
    funext fun i => congrArg List.length (m.queue ⟨v,i⟩ (by change Front ((ρ.cfg t).status v); simp [hs,Front]))
  cases hi : (A v (x v)).step s with
  | send i n | tau n =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] at step
    exact Or.inl ⟨n,by rw [←step]; apply Function.update_self,by simp [Config.act,hs,ha,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi]⟩
  | complete o =>
    simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] at step
    exact Or.inr ⟨⟨o,(B v o).init⟩,by rw [←step]; apply Function.update_self,by simp [Config.act,ha,Algorithm.progs,hi]⟩
  | test gs fl sc =>
    have same : fireFrom (a.lens v) gs 0 = fireFrom ((ρ.cfg t).lens v) gs 0 := by rw [lens]; exact pureA.sameTest t v hs hi
    have act : a.act v = (ρ.cfg t).act v := by simp [Config.act,hs,ha,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,same]
    cases hf : fireFrom ((ρ.cfg t).lens v) gs 0 with
    | none => cases fl with
      | none => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] at step
      | some n => simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf] at step
                  exact Or.inl ⟨n,by rw [←step]; apply Function.update_self,act⟩
    | some tr => obtain ⟨n,g,p⟩ := tr; cases ht : g.take <;> simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi,hf,ht] at step <;>
                 exact Or.inl ⟨sc n p,by rw [←step]; apply Function.update_self,act⟩

private def oldView (v : G.V) (t : ℕ) :=
  match ρ.ev t with
  | some (.wake w) => if w=v then some (none,projA ((ρ.cfg (t+1)).status v)) else none
  | some (.op w) => if w=v then match (ρ.cfg t).status v,(ρ.cfg (t+1)).status v with
    | .running (.inl _),.running (.inr ⟨o,_⟩) => some (some Act.complete,.completed o)
    | .running (.inl _),st => some ((ρ.cfg t).act v,projA st)
    | _,_ => none
    else none
  | _ => none

private def localView (v : G.V) (ev : Option (Event G)) (a z : AC A x) :=
  match ev with
  | some (.wake w) => if w=v then some (none,z.status v) else none
  | some (.op w) => if w=v then some (a.act v,z.status v) else none
  | _ => none

private theorem eventView (pureA : PureA ρ) (r : Replay A B x ρ) (v : G.V) (t : ℕ) :
    oldView (ρ := ρ) v t = localView v (events A B x ρ t) (r.state t) (r.state (t+1)) := by
  have next := (r.matchesAt (t+1)).status v
  cases ev : ρ.ev t with
  | none => simp [oldView,localView,events,keep,ev] <;> rfl
  | some e => cases e with
    | wake w =>
      by_cases eq : w=v
      · subst w; have step := ρ.next t; rw [ev] at step
        cases hs : (ρ.cfg t).status v with
        | running | completed => simp [Config.step,hs] at step
        | asleep => by_cases quiet : (ρ.cfg t).Quiet
                    · simp [Config.step,hs,quiet] at step
                      have h : (ρ.cfg (t+1)).status v = .running (.inl (A v (x v)).init) := by rw [←step]; simp; rfl
                      rw [h] at next; simp [oldView,localView,events,keep,ev,h,projA,Agrees] at *; rw [next]; rfl
                    · simp [Config.step,hs,quiet] at step
      · simp [oldView,localView,events,keep,ev,eq] <;> rfl
    | deliver p => cases tr : (ρ.cfg t).transit p with
      | nil => simp [oldView,localView,events,keep,ev,tr] <;> rfl
      | cons tag tl => cases tag <;> simp [oldView,localView,events,keep,ev,tr] <;> rfl
    | op w =>
      by_cases eq : w=v
      · subst w; cases hs : (ρ.cfg t).status v with
        | asleep | completed => simp [oldView,localView,events,keep,ev,hs] <;> rfl
        | running st => cases st with
          | inr => simp [oldView,localView,events,keep,ev,hs] <;> rfl
          | inl s =>
            obtain ⟨n,h,act⟩|⟨⟨o,b⟩,h,act⟩ := opView pureA (r.matchesAt t) hs ev <;> rw [h] at next <;>
              simp [oldView,localView,events,keep,ev,hs,h,act,projA,Agrees] at *
            all_goals rw [next]; rfl
      · cases hs : (ρ.cfg t).status w with
        | asleep | completed => simp [oldView,localView,events,keep,ev,hs,eq] <;> rfl
        | running st => cases st <;> simp [oldView,localView,events,keep,ev,hs,eq] <;> rfl

/-- The A projection preserves the sequence of operations and resulting local
states, including the handoff (an A completion, not an internal tau). -/
theorem phaseATrace (pureA : PureA ρ) (fair : IsFair ρ) (r : Replay A B x ρ) (v : G.V) :
    SameSeq (ρ.phaseATrace v) ((standalone r fair pureA).localTrace v) := by
  let E := events A B x ρ
  let α := standalone r fair pureA
  apply PulseProjection.traceClock E (oldView (ρ := ρ) v) (fun n => localView v (α.ev n) (α.cfg n) (α.cfg (n+1)))
  · intro t gap; rw [eventView pureA r]; change E t = none at gap; change localView v (E t) _ _ = _; rw [gap]; rfl
  · intro n; let j := PulseProjection.last E (PulseProjection.start E n)
    have low : PulseProjection.start E n ≤ j := by have h := PulseProjection.start_lt E n; change _ < j+1 at h; omega
    have align : r.state j = α.cfg n := PulseProjection.inBlock E _ r.silent low (Nat.lt_succ_self _)
    rw [eventView pureA r]; change localView v (E j) (α.cfg n) (r.state (j+1)) = localView v (E j) (r.state j) (r.state (j+1)); rw [align]

end EulerianLE.ComposableA
end

section
namespace EulerianLE.ProjectB
variable {G : Network} {In O Z : G.V → Type} {A : Algorithm G.V G.deg In O} {B : Algorithm G.V G.deg O Z} {x : ∀ v, In v} {y : ∀ v, O v}
variable {ρ : Run ((A.comp B).progs x) (compTag A B x)}

private def old (v : G.V) (k : ℕ) : Option (Option (Act (G.deg v)) × Status (Σ o, (B v o).State) (Z v)) :=
  match ρ.ev k with
  | some (.op w) => if w=v then match (ρ.cfg k).status v,(ρ.cfg (k+1)).status v with
    | .running (.inl _), .running (.inr s) => some (none,.running s)
    | .running (.inr _), st => some ((ρ.cfg k).act v,projB st)
    | _, _ => none
    else none
  | _ => none

private def view (v : G.V) (ev : Option (Event G)) (b z : Config G (B.progs y)) : Option (Option (Act (G.deg v)) × Status (Σ o, (B v o).State) (Z v)) :=
  match ev with
  | some (.op w) => if w=v then some (b.act v,liftB (y v) (z.status v)) else none
  | some (.wake w) => if w=v then some (none,liftB (y v) (z.status v)) else none
  | _ => none

private theorem event_eq (pa : PureA ρ) (pb : PureB ρ) (agree : InputsAgree ρ y) (v : G.V) (t : ℕ) :
    old (ρ := ρ) v t = view v (events ρ t) (simulate ρ y t) (simulate ρ y (t+1)) := by
  have m := (replay pa pb agree t).1
  have nxt := (replay pa pb agree (t+1)).1.status v
  cases ev : ρ.ev t with
  | none => simp [old,view,events,keep,ev] <;> rfl
  | some e => cases e with
    | wake => simp [old,view,events,keep,ev] <;> rfl
    | deliver p => cases ht : (ρ.cfg t).transit p with
      | nil => simp [old,view,events,keep,ev,ht] <;> rfl
      | cons a tl => cases a <;> simp [old,view,events,keep,ev,ht] <;> rfl
    | op w => by_cases eq : w=v
              · subst w; cases hs : (ρ.cfg t).status v with
                | asleep | completed => simp [old,view,events,keep,ev,hs] <;> rfl
                | running st => cases st with
                  | inr bs =>
                    obtain ⟨o,s⟩ := bs; have ho := agree t v o s hs; subst o
                    have cur := m.status v; rw [hs] at cur
                    have hb : (simulate ρ y t).status v = .running s := by cases h : (simulate ρ y t).status v with
                      | asleep | completed => simp [projB,liftB,h] at cur
                      | running u => simp [projB,liftB,h] at cur; congr; exact eq_of_heq (Sigma.mk.inj cur).2.symm
                    have act : (simulate ρ y t).act v = (ρ.cfg t).act v := by
                      cases hi : (B v (y v)).step s with
                      | test gs fl sc => simp [Config.act,hs,hb,Algorithm.progs,Algorithm.comp,NodeProg.comp,Instr.map,hi,sameTest pb m hs hi]
                      | send | complete | tau => simp [Config.act,hs,hb,Algorithm.progs,Algorithm.comp,NodeProg.comp,Instr.map,hi]
                    simp [old,view,events,keep,ev,hs,nxt,act] <;> rfl
                  | inl s =>
                    have drop (d : events ρ t = none) : old (ρ := ρ) v t = none := by
                      have sm : simulate ρ y (t+1) = simulate ρ y t := by unfold events at d; simp [simulate,d]
                      rw [sm,←m.status,hs] at nxt
                      cases hz : (ρ.cfg (t+1)).status v with
                      | asleep | completed => simp [old,ev,hs,hz] <;> rfl
                      | running st => cases st <;> simp_all [old,projB]
                    cases hi : (A v (x v)).step s with
                    | complete o =>
                      have step := ρ.next t; rw [ev] at step; simp [Config.step,hs,Algorithm.progs,Algorithm.comp,NodeProg.comp,hi] at step
                      have hz : (ρ.cfg (t+1)).status v = .running (.inr ⟨o,(B v o).init⟩) := by rw [←step]; apply Function.update_self
                      rw [hz] at nxt; simp [old,view,events,keep,ev,hs,hi,hz,←nxt,projB] <;> rfl
                    | tau | send | test => have d : events ρ t = none := by simp [events,keep,ev,hs,hi]
                                           rw [drop d,d]; rfl
              · simp only [old,ev,if_neg eq]; cases hs : (ρ.cfg t).status w with
                | asleep | completed => simp [view,events,keep,ev,hs] <;> rfl
                | running st => cases st with
                  | inr => simp [view,events,keep,ev,hs,eq] <;> rfl
                  | inl s => cases hi : (A w (x w)).step s <;> simp [view,events,keep,ev,hs,hi,eq] <;> rfl

private theorem mappedPrefix (β : Run (B.progs y) (stdTag _)) (v : G.V) (n : ℕ) :
    (β.localTrace v n).map (fun e => (e.1,liftB (τ := fun o => (B v o).State) (y v) e.2)) =
      (List.range n).filterMap (fun j => view v (β.ev j) (β.cfg j) (β.cfg (j+1))) := by
  rw [Run.localTrace,List.map_filterMap]; apply List.filterMap_congr; intro j _
  cases h : β.ev j with
  | none => rfl
  | some e => cases e with
    | deliver => rfl
    | wake w | op w => by_cases eq : w=v <;> simp [view,h,eq] <;> rfl

theorem phaseBTrace (pa : PureA ρ) (pb : PureB ρ) (agree : InputsAgree ρ y) (past : Past ρ) (fair : IsFair ρ) (v : G.V) :
    SameSeq (ρ.phaseBTrace v) (fun t => ((standalone pa pb agree past fair).localTrace v t).map fun e => (e.1,liftB (τ := fun o => (B v o).State) (y v) e.2)) := by
  let E := events ρ; let β := standalone pa pb agree past fair
  simp only [mappedPrefix]
  apply PulseProjection.traceClock E (old (ρ := ρ) v) (fun n => view v (β.ev n) (β.cfg n) (β.cfg (n+1)))
  · intro t gap; rw [event_eq pa pb agree]; change E t = none at gap; change view v (E t) _ _ = _; rw [gap]; rfl
  · intro n; let j := PulseProjection.last E (PulseProjection.start E n)
    have low : PulseProjection.start E n ≤ j := by have h := PulseProjection.start_lt E n; change _ < j+1 at h; omega
    have align : simulate ρ y j = β.cfg n := PulseProjection.inBlock E _ (by intro t ht; unfold E events at ht; simp [simulate,ht]) low (Nat.lt_succ_self _)
    rw [event_eq pa pb agree]; change view v (E j) (β.cfg n) _ = view v (E j) (simulate ρ y j) _; rw [align]; rfl

end EulerianLE.ProjectB
end

section
open EulerianLE
theorem compositionSplitSix {G : Network} {In O₁ O₂ : G.V → Type} (A : Algorithm G.V G.deg In O₁)
    (I : Set (∀ v, In v)) (hA : IsComposable A I) (B : Algorithm G.V G.deg O₁ O₂)
    (x : ∀ v, In v) (hx : x ∈ I) (ρ : Run ((A.comp B).progs x) (compTag A B x)) (hρ : IsFair ρ) :
    ∃ (ρA : Run (A.progs x) (stdTag _)) (y : ∀ v, O₁ v) (ρB : Run (B.progs y) (stdTag _)),
      IsFair ρA ∧ ρA.Outputs y ∧ IsFair ρB ∧
      (∀ v, SameSeq (ρ.phaseATrace v) (ρA.localTrace v)) ∧
      (∀ v, SameSeq (ρ.phaseBTrace v) fun t =>
        (ρB.localTrace v t).map fun e => (e.1, liftB (τ := fun o => (B v o).State) (y v) e.2)) ∧
      (TerminatesOn B {y} → ∀ v o, ρ.CompletesWith v o ↔ ρB.CompletesWith v o) := by
  have pa := PureA.ofComposable hA hx ρ hρ
  have pb := PureB.ofComposable hA hx ρ hρ
  let r := Projected.replay pa
  let α := Projected.standalone r hρ pa
  have af : IsFair α := Projected.standFair r hρ pa
  choose y out using hA.1 x hx α af
  have am (t : ℕ) : ∃ n, Projected.Matches A B x (ρ.cfg t) (α.cfg n) := by
    obtain ⟨n,_,hl,hu⟩ := PulseProjection.cover (Projected.events A B x ρ) (n := 0) (t := t) (Nat.zero_le _)
    have align : r.state t = α.cfg n := PulseProjection.inBlock _ _ r.silent hl hu
    exact ⟨n,align ▸ r.matchesAt t⟩
  have agree : ProjectB.InputsAgree ρ y := fun _ _ _ _ h => ComposableA.handoffOutput out am h
  have past : ProjectB.Past ρ := ComposableA.eventuallyPastA (α := α) out (fun n => ⟨_,r.matchesAt _⟩)
  let β := ProjectB.standalone pa pb agree past hρ
  refine ⟨α,y,β,af,out,ProjectB.standFair pa pb agree past hρ,ComposableA.phaseATrace pa hρ r,ProjectB.phaseBTrace pa pb agree past hρ,?_⟩
  intro _ v o
  have done (t : ℕ) : (ρ.cfg t).status v = .completed o ↔ (ProjectB.simulate ρ y t).status v = .completed o := by
    have eq := (ProjectB.replay pa pb agree t).1.status v
    cases hs : (ρ.cfg t).status v with
    | running st => cases st <;> cases hb : (ProjectB.simulate ρ y t).status v <;> simp_all [projB,liftB]
    | asleep | completed => cases hb : (ProjectB.simulate ρ y t).status v <;> simp_all [projB,liftB]
  constructor
  · rintro ⟨t,ht⟩
    exact PulseProjection.visits (ProjectB.events ρ) (ProjectB.simulate ρ y) (by intro k h; unfold ProjectB.events at h; simp [ProjectB.simulate,h]) (fun b => b.status v = .completed o) ⟨t,(done t).mp ht⟩
  · rintro ⟨n,hn⟩; exact ⟨_,(done _).mpr hn⟩
end

section
namespace EulerianLE.CompositionClosure
variable {G : Network} {In O₁ O₂ : G.V → Type}

/-- First half of Lemma 7. The machine uses `stdTag` when running on its own,
whereas the decomposition lemma uses phase tags. Neither changes the schedule. -/
theorem terminates (A : Algorithm G.V G.deg In O₁) (B : Algorithm G.V G.deg O₁ O₂)
    (I : Set (∀ v, In v)) (J : Set (∀ v, O₁ v)) (hA : IsComposable A I)
    (hAJ : ∀ x ∈ I, ∀ α : Run (A.progs x) (stdTag _), IsFair α → ∀ y, α.Outputs y → y ∈ J)
    (hB : TerminatesOn B J) : TerminatesOn (A.comp B) I := by
  intro x hx ρ fair v
  let σ := RunRetag.run ρ (compTag A B x)
  obtain ⟨α,y,β,af,out,bf,_,_,done⟩ := _root_.compositionSplitSix A I hA B x hx σ (RunRetag.fair ρ _ fair)
  have hy := hAJ x hx α af y out
  have term : TerminatesOn B {y} := by intro z hz; have e : z = y := hz; rw [e]; exact hB y hy
  obtain ⟨o,ho⟩ := hB y hy β bf v
  obtain ⟨t,ht⟩ := (done term v o).mpr ho; exact ⟨o,t,by rwa [RunRetag.status] at ht⟩

end EulerianLE.CompositionClosure
end

section
namespace EulerianLE.CompositionClosure
open BufferEffect ThreePhaseFIFO
variable {G : Network} {In X Y Z : G.V → Type}
variable {A : Algorithm G.V G.deg In X} {B : Algorithm G.V G.deg X Y} {C : Algorithm G.V G.deg Y Z} {x : ∀ v, In v} {y : ∀ v, X v}
variable {ρ : Run (((A.comp B).comp C).progs x) (compTag (A.comp B) C x)}
private abbrev L (ρ : Run (((A.comp B).comp C).progs x) (compTag (A.comp B) C x)) := withHistory A B C x ρ
private abbrev R (ρ : Run (((A.comp B).comp C).progs x) (compTag (A.comp B) C x)) := atA A B C x ρ
variable (pa : PureA (R ρ)) (pb : PureB (R ρ)) (agree : ProjectB.InputsAgree (R ρ) y)

include pa pb agree

private theorem suffixMatch (t : ℕ) (v : G.V) : projB (((R ρ).cfg t).status v) = liftB (y v) ((suffixState (R ρ) y t).status v) := by
  rw [suffixStatus pa pb agree]; exact (ProjectB.replay pa pb agree t).1.status v

private theorem invariant (t : ℕ) : Related (buffers ((L ρ).cfg t)) (buffers ((R ρ).cfg t)) (buffers (suffixState (R ρ) y t)) := by
  induction t with
  | zero => rw [(L ρ).start,(R ρ).start]; exact ⟨fun _ => .nil,fun _ => .nil⟩
  | succ t ih =>
    have nxt : buffers (suffixState (R ρ) y (t+1)) = applyEffect (buffers (suffixState (R ρ) y t)) (effect (compTag B C y) (suffixState (R ρ) y t) (ProjectB.events (R ρ) t)) := by
      cases he : ProjectB.events (R ρ) t with
      | some e => exact BufferEffect.step (suffixMove pa pb agree t e he)
      | none => simp only [suffixState,RetagStream.state,he,effect,applyEffect]
    rw [BufferEffect.next,BufferEffect.next,nxt]
    exact preserve ih ((R ρ).ev t) (fun v => congrFun (atA_status A B C x ρ t).symm v) (suffixMatch pa pb agree t) (pa t) (pb t)

private theorem obsSuffix {t v s} (hs : ((R ρ).cfg t).status v = .running (.inr ⟨y v,s⟩)) (hb : (suffixState (R ρ) y t).status v = .running s) :
    ((L ρ).cfg t).observed v = (suffixState (R ρ) y t).observed v := by
  have inv := invariant pa pb agree t
  have hl := (congrFun (atA_status A B C x ρ t).symm v).trans hs
  have ins : ((A.comp (B.comp C)).progs x v).step (.inr ⟨y v,s⟩) = (((B.comp C).progs y v).step s).map (fun n => .inr ⟨y v,n⟩) := rfl
  cases hi : ((B.comp C).progs y v).step s with
  | send | tau | complete => simp only [Config.observed,hl,hb,ins,hi,Instr.map]
  | test gs fl sc =>
    have mapped := ins; rw [hi] at mapped; simp only [Instr.map] at mapped
    have ban : Phase.first ∉ readGuard (fun i => ((R ρ).cfg t).queue ⟨v,i⟩) gs := by rw [←observedTest hs mapped]; exact pb t v _ hs
    have eq := (readInBC (fun i => ((L ρ).cfg t).queue ⟨v,i⟩) (fun i => ((R ρ).cfg t).queue ⟨v,i⟩) (fun i => (suffixState (R ρ) y t).queue ⟨v,i⟩) (fun i => inv.queue ⟨v,i⟩) gs ban).2
    exact (observedTest hl mapped).trans (eq.trans (observedTest hb hi).symm)

private theorem excludesAt (t : ℕ) (v : G.V)
    (sep : ∃ (β : Run ((B.comp C).progs y) (compTag B C y)) (n : ℕ),
      suffixState (R ρ) y t = β.cfg n ∧ PureA β ∧ PureB β) :
    (∀ s, (ρ.cfg t).status v = .running (.inr s) → Phase.first ∉ (ρ.cfg t).observed v) ∧
    (∀ s, (ρ.cfg t).status v = .running (.inl s) → Phase.second ∉ (ρ.cfg t).observed v) := by
  obtain ⟨β,n,hat,first,second⟩ := sep
  have proj := congrArg (fun c => c.status v) (MachineProjection.lift_cfg (forget A B C x) ρ t)
  change MachineProjection.stat (forget A B C x) v (((L ρ).cfg t).status v) = (ρ.cfg t).status v at proj
  rw [←congrFun (atA_status A B C x ρ t) v] at proj
  rw [originalObserved A B C x ρ]; cases hs : ((R ρ).cfg t).status v with
  | asleep | completed => simp [hs,MachineProjection.stat] at proj; simp [←proj]
  | running st => cases st with
    | inl s =>
      simp [hs,MachineProjection.stat,forget,Reassociate.forget] at proj; simp only [←proj]; constructor
      · intro a h; cases h
      · intro _ _; exact observedInA (congrFun (atA_status A B C x ρ t).symm v) (fun i => ⟨_,(invariant pa pb agree t).queue ⟨v,i⟩⟩) (pa t v s hs)
    | inr q => obtain ⟨o,s⟩ := q
               have oe := agree t v o s hs; subst o
               have m := suffixMatch pa pb agree t v; rw [hs] at m
               have hb : (suffixState (R ρ) y t).status v = .running s := by
                 cases hh : (suffixState (R ρ) y t).status v with
                 | asleep | completed => simp [projB,liftB,hh] at m
                 | running u => simp [projB,liftB,hh] at m; congr; exact eq_of_heq (Sigma.mk.inj m).2.symm
               rw [obsSuffix pa pb agree hs hb,hat]; rw [hat] at hb
               cases s with
               | inl b => simp [hs,MachineProjection.stat,forget,Reassociate.forget] at proj
                          constructor
                          · intro a h; rw [←proj] at h; cases h
                          · intro _ _; exact first n v _ hb
               | inr c => simp [hs,MachineProjection.stat,forget,Reassociate.forget] at proj
                          constructor
                          · intro _ _; exact second n v _ hb
                          · intro a h; rw [←proj] at h; cases h

private theorem excludes (past : ProjectB.Past (R ρ)) (fair : IsFair (R ρ)) {J : Set (∀ v, X v)} (hB : IsComposable B J) (hy : y ∈ J) (t : ℕ) (v : G.V) :
    (∀ s, (ρ.cfg t).status v = .running (.inr s) → Phase.first ∉ (ρ.cfg t).observed v) ∧
    (∀ s, (ρ.cfg t).status v = .running (.inl s) → Phase.second ∉ (ρ.cfg t).observed v) := by
  obtain ⟨β,bf,visit⟩ := suffixVisit pa pb agree past fair; obtain ⟨n,hat⟩ := visit t
  exact excludesAt pa pb agree t v ⟨β,n,hat,PureA.ofComposable hB hy β bf,PureB.ofComposable hB hy β bf⟩

omit pa pb agree in
theorem closure {I : Set (∀ v, In v)} {J : Set (∀ v, X v)} (hA : IsComposable A I)
    (hAJ : ∀ x ∈ I, ∀ α : Run (A.progs x) (stdTag _), IsFair α → ∀ y, α.Outputs y → y ∈ J)
    (hB : IsComposable B J) : IsComposable (A.comp B) I := by
  refine ⟨terminates A B I J hA hAJ hB.1,?_⟩; intro Z C x hx ρ hρ t v _
  let σ := atA A B C x ρ; have fair : IsFair σ := atA_fair A B C x ρ hρ
  have pa := PureA.ofComposable hA hx σ fair; have pb := PureB.ofComposable hA hx σ fair
  obtain ⟨α,y,af,out,forward,back⟩ := ComposableA.existsRun hA hx σ fair
  have agree : ProjectB.InputsAgree σ y := fun _ _ _ _ hs => ComposableA.handoffOutput out forward hs
  exact excludes pa pb agree (ComposableA.eventuallyPastA out back) fair hB (hAJ x hx α af y out) t v

end EulerianLE.CompositionClosure
end

namespace EulerianLE
theorem fromConditions {G : Network} {In O₁ : G.V → Type} (A : Algorithm G.V G.deg In O₁)
    (I : Set (∀ v, In v)) (hT : TerminatesOn A I) (d : ℕ)
    (h1 : ∀ x ∈ I, ∀ u, LocalCond1 (A u (x u)))
    (h2 : ∀ x ∈ I, ∀ u, LocalCond2 (A u (x u)) d)
    (h3 : ∀ x ∈ I, ∀ u, LocalCond3 (A u (x u))) : IsComposable A I := by
  refine ⟨hT,?_⟩; intro O₂ B x hx ρ fair t v _
  have pa : PureA ρ := fun k w _ => PhaseSeparation.noBObservedInA A B x ρ (h2 x hx) (h3 x hx) k w
  exact ⟨fun _ hb => Projected.noAInB (Projected.replay pa) fair hx hT (h1 x hx)
    (h2 x hx) (h3 x hx) t v hb, fun _ ha => PhaseSeparation.noBObservedInA A B x ρ (h2 x hx) (h3 x hx) t v ha⟩
end EulerianLE

namespace EulerianLE.ChunkParallel

variable {d : ℕ} {S O : Type}
private abbrev Branches (d : ℕ) (S : Type) := List (List (Frame d S))

private theorem indexed {α : Type} (xs : List α) (base n : ℕ) (a : α) (h : (n,a) ∈ withIdx xs base) :
    ∃ j, n = base+j ∧ xs[j]? = some a := by
  induction xs generalizing base with
  | nil => simp [withIdx] at h
  | cons x xs ih =>
    simp only [withIdx,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|h
    · exact ⟨0,by simp,rfl⟩
    · obtain ⟨j,hn,hj⟩ := ih (base+1) h; exact ⟨j+1,by omega,hj⟩

private theorem activeMem (xs : List (ℕ × BStep d S)) {n b} (h : firstActive xs = some (n,b)) :
    (n,b) ∈ xs ∧ b ≠ .finished ∧ ∀ g k, b ≠ .block g k := by
  induction xs with
  | nil => simp [firstActive] at h
  | cons x xs ih =>
    obtain ⟨j,x⟩ := x
    cases x <;> simp [firstActive] at h
    all_goals first | (obtain ⟨rfl,rfl⟩ := h; simp) | (obtain ⟨hm,ok⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm,ok⟩)

private theorem blockedMem (xs : List (ℕ × BStep d S)) {n g f} (h : (n,g,f) ∈ blockedOf xs) :
    (n,BStep.block g f) ∈ xs := by
  induction xs with
  | nil => simp [blockedOf] at h
  | cons x xs ih =>
    obtain ⟨j,x⟩ := x
    cases x <;> simp only [blockedOf,List.mem_cons,Prod.mk.injEq] at h
    all_goals first | (rcases h with ⟨rfl,rfl,rfl⟩|h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih h)) | exact List.mem_cons_of_mem _ (ih h)

private theorem fired {α : Type} (f : α → Guard d) (xs : List α) (q : Fin d → ℕ) (base n : ℕ)
    {g p} (h : fireFrom q (xs.map f) base = some (n,g,p)) :
    ∃ j a, xs[j]? = some a ∧ n = base+j ∧ f a = g ∧ p ∈ g.ports := by
  induction xs generalizing base with
  | nil => simp [fireFrom] at h
  | cons x xs ih =>
    cases hs : (f x).select q with
    | some u =>
      simp [fireFrom,hs] at h; obtain ⟨rfl,rfl,rfl⟩ := h
      refine ⟨0,x,rfl,by simp,rfl,?_⟩
      have ok := List.find?_some hs; simp at ok; exact ok.1
    | none =>
      obtain ⟨j,a,hj,hn,hg,hp⟩ := ih (base+1) (by simpa [fireFrom,hs] using h)
      exact ⟨j+1,a,hj,by omega,hg,hp⟩

/-- The selected index is an index into the original list of branches, even
when finished/blocked branches earlier in the list have been skipped. -/
def Pick (ctx : Ctx d S) (bs : List (List (Frame d S))) (j : ℕ) (b : BStep d S) : Prop :=
  ∃ st, bs[j]? = some st ∧ bstep ctx st = b

private theorem pickMem (ctx : Ctx d S) (bs : Branches d S) {j b}
    (hm : (j,b) ∈ withIdx (bs.map (bstep ctx)) 0) : Pick ctx bs j b := by
  obtain ⟨n,hn,hs⟩ := indexed _ _ _ _ hm; simp at hn; subst j
  rw [List.getElem?_map] at hs; cases h : bs[n]? with
  | none => simp [h] at hs
  | some st => exact ⟨st,h,by simpa [h] using hs⟩

/-- A specification of a single parallel interpreter instruction. For tests,
we record both the syntactic guards (important for port termination) and the
actual successor for every queue profile on which a guard fires. -/
inductive Dispatch (ctx : Ctx d S) (main : List (Frame d S)) (bs : List (List (Frame d S)))
    (out : Ctx d S → O) : Instr d (RunState d S) O → Prop where
  | join (h : ∀ st ∈ bs, st = []) : Dispatch ctx main bs out (.tau ⟨ctx,main,none⟩)
  | halt (j) (h : Pick ctx bs j .halt) : Dispatch ctx main bs out (.complete (out ctx))
  | tau (j c s) (h : Pick ctx bs j (.tau c s)) : Dispatch ctx main bs out (.tau ⟨c,main,some (bs.set j s)⟩)
  | send (j i c s) (h : Pick ctx bs j (.send i c s)) : Dispatch ctx main bs out (.send i ⟨c,main,some (bs.set j s)⟩)
  | test (gs sc) (guards : ∀ g ∈ gs, ∃ j f, Pick ctx bs j (.block g f))
      (success : ∀ q n g p, fireFrom q gs 0 = some (n,g,p) → p ∈ g.ports ∧
        ∃ j f, Pick ctx bs j (.block g f) ∧ sc n p = ⟨(f p).1,main,some (bs.set j (f p).2)⟩) :
      Dispatch ctx main bs out (.test gs none sc)

theorem dispatch (ctx : Ctx d S) (main : List (Frame d S)) (bs : List (List (Frame d S))) (out : Ctx d S → O) :
    Dispatch ctx main bs out (RunState.step out ⟨ctx,main,some bs⟩) := by
  let xs := withIdx (bs.map (bstep ctx)) 0
  cases ha : firstActive xs with
  | some pair =>
    obtain ⟨j,b⟩ := pair; obtain ⟨hm,hfin,hblock⟩ := activeMem xs ha; have h := pickMem ctx bs hm
    change firstActive (withIdx (bs.map (bstep ctx)) 0) = some (j,b) at ha
    cases b with
    | finished => contradiction
    | block g f => exact (hblock g f rfl).elim
    | halt => simpa [RunState.step,ha] using Dispatch.halt (main := main) (out := out) j h
    | tau c s => simpa [RunState.step,ha] using Dispatch.tau (main := main) (out := out) j c s h
    | send i c s => simpa [RunState.step,ha] using Dispatch.send (main := main) (out := out) j i c s h
  | none =>
    change firstActive (withIdx (bs.map (bstep ctx)) 0) = none at ha
    simp only [RunState.step,ha]
    split
    · rename_i h; apply Dispatch.join; simpa using h
    · apply Dispatch.test
      · intro g h; obtain ⟨⟨j,g',f⟩,hm,rfl⟩ := List.mem_map.mp h
        exact ⟨j,f,pickMem ctx bs (blockedMem xs hm)⟩
      · intro q n g p hf
        obtain ⟨u,⟨j,g',f⟩,hu,hn,hg,hp⟩ := fired _ _ _ _ _ hf
        simp only [Nat.zero_add] at hn; subst u; subst g
        exact ⟨hp,j,f,pickMem ctx bs (blockedMem xs (List.mem_of_getElem? hu)),by simp [hu]⟩

private theorem indexMem {α : Type} {xs : List α} {n a} (h : xs[n]? = some a) (base : ℕ) :
    (base+n,a) ∈ withIdx xs base := by
  induction xs generalizing base n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => simp at h; subst a; simp [withIdx]
    | succ n => exact List.mem_cons_of_mem _ (by rw [show base + (n+1) = base+1+n by omega]; exact ih h (base+1))

private theorem allWaiting (xs : List (ℕ × BStep d S)) (ha : firstActive xs = none)
    {j b} (hm : (j,b) ∈ xs) : b = .finished ∨ ∃ g f, b = .block g f ∧ (j,g,f) ∈ blockedOf xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨u,hd⟩ := x
    cases hd <;> simp [firstActive] at ha
    all_goals rcases List.mem_cons.mp hm with he|hh
    all_goals first | (cases he; simp [blockedOf]) | (rcases ih ha hh with h|⟨g,f,h,hmem⟩; exact Or.inl h; exact Or.inr ⟨g,f,h,by simp [blockedOf,hmem]⟩)

/-- A blocked parallel test lists *every* waiting branch, not just the branch
that wins if a guard fires. This converse is needed for progress. -/
theorem testCovers {ctx : Ctx d S} {main : List (Frame d S)} {bs : List (List (Frame d S))} {out : Ctx d S → O}
    {gs fl sc} (ins : RunState.step out ⟨ctx,main,some bs⟩ = .test gs fl sc)
    {j b} (pick : Pick ctx bs j b) (active : b ≠ .finished) : ∃ g f, b = .block g f ∧ g ∈ gs := by
  obtain ⟨st,hst,hb⟩ := pick
  have hm := indexMem (List.getElem?_map (f := bstep ctx) (l := bs) (i := j) ▸ (show (bs[j]?).map (bstep ctx) = some b by simp [hst,hb])) 0
  simp only [Nat.zero_add] at hm
  unfold RunState.step at ins
  cases ha : firstActive (withIdx (bs.map (bstep ctx)) 0) with
  | some z => obtain ⟨idx,x⟩ := z; cases x <;> simp [ha] at ins
  | none =>
    simp only [ha] at ins; split at ins
    · contradiction
    · cases ins
      obtain h|⟨g,f,rfl,mem⟩ := allWaiting _ ha hm
      · contradiction
      · exact ⟨g,f,rfl,List.mem_map.mpr ⟨_,mem,rfl⟩⟩

theorem readyGuard {gs : List (Guard d)} (g : Guard d) (hg : g ∈ gs) (q : Fin d → ℕ) (i : Fin d)
    (hmem : i ∈ g.ports) (hneed : max g.need 1 ≤ q i) (k : ℕ) : fireFrom q gs k ≠ none := by
  induction gs generalizing k with
  | nil => contradiction
  | cons a gs ih =>
    cases h : a.select q with
    | some p => simp [fireFrom,h]
    | none =>
      rcases List.mem_cons.mp hg with rfl|hg
      · have := List.find?_eq_none.mp h i (List.mem_finRange i); simp [hmem,hneed] at this
      · simpa [fireFrom,h] using ih hg (k+1)

end EulerianLE.ChunkParallel
namespace EulerianLE.CountingChunk
open ChunkParallel
variable {d : ℕ}
private abbrev C := Code d (Store d)
private abbrev Stk (d : ℕ) := List (Frame d (Store d))
private inductive Line | send₀ | wait₁ | take₁ | send₁ | wait₂ | take₂ | done | exit
private def stk (i : Fin d) : Line → Stk d
  | .send₀ => [.code (.send i (.recv i 1 (.send i (.recv i 1 .done))))]
  | .wait₁ => [.code (.recv i 1 (.send i (.recv i 1 .done)))]
  | .take₁ => [.code (takeN i 1 (.send i (.recv i 1 .done)))]
  | .send₁ => [.code (.send i (.recv i 1 .done))]
  | .wait₂ => [.code (.recv i 1 .done)]
  | .take₂ => [.code (takeN i 1 .done)]
  | .done => [.code .done]
  | .exit => []
private def ns : Line → ℕ
  | .send₀ => 0
  | .wait₁ | .take₁ | .send₁ => 1
  | _ => 2
private def nc : Line → ℕ
  | .send₀ | .wait₁ | .take₁ => 0
  | .send₁ | .wait₂ | .take₂ => 1
  | _ => 2
private def no : Line → ℕ
  | .send₀ | .wait₁ => 0
  | .take₁ | .send₁ | .wait₂ => 1
  | _ => 2

private structure Tracks (bs : List (Stk d)) (ls : Fin d → Line) : Prop where
  len : bs.length = d
  pos : ∀ i : Fin d, bs[i.val]? = some (stk i (ls i))

private theorem replace {bs : List (Stk d)} {ls} (h : Tracks bs ls) (i : Fin d) (l : Line) :
    Tracks (bs.set i.val (stk i l)) (Function.update ls i l) := by
  refine ⟨by simpa using h.len,?_⟩; intro j
  by_cases h' : j = i
  · subst j; simp [h.len,i.isLt]
  · have hv : j.val ≠ i.val := fun eq => h' (Fin.ext eq)
    simp [Ne.symm hv,Function.update_of_ne h',h.pos]

private theorem picked {bs : List (Stk d)} {ls} (h : Tracks bs ls) {ctx j b} (pick : Pick ctx bs j b) :
    ∃ i : Fin d, j = i.val ∧ bstep ctx (stk i (ls i)) = b := by
  obtain ⟨st,hs,hb⟩ := pick
  have idx : j < d := by by_contra! h'; rw [List.getElem?_eq_none (by simpa [h.len] using h')] at hs; contradiction
  let i : Fin d := ⟨j,idx⟩
  exact ⟨i,rfl,by rw [show stk i (ls i) = st from Option.some.inj ((h.pos i).symm.trans hs)]; exact hb⟩

private abbrev Prog (x : ChunkIO d) := chunkProg d .counting x
private def Counters {x : ChunkIO d} (c : LConfig (Prog x)) (ls : Fin d → Line) :=
  ∀ i, c.sent i = ns (ls i) ∧ c.consumed i = nc (ls i) ∧ c.obs i = no (ls i)

private theorem ctSend {x : ChunkIO d} (c : LConfig (Prog x)) {ls : Fin d → Line}
    (ct : Counters c ls) (i : Fin d) (l : Line)
    (hh : ns l = ns (ls i) + 1 ∧ nc l = nc (ls i) ∧ no l = no (ls i)) (st : (Prog x).State) :
    Counters (x := x) {c with status := .running st, sent := Function.update c.sent i (c.sent i+1)} (Function.update ls i l) := by
  intro j; specialize ct j; by_cases he : j = i
  · subst j; simp [hh.1,hh.2.1,hh.2.2,ct]
  · simpa [Function.update,he] using ct

private theorem ctTest {x : ChunkIO d} (c : LConfig (Prog x)) {ls : Fin d → Line}
    (ct : Counters c ls) (i : Fin d) (l : Line) (g : Guard d) (p : Fin d) (st : (Prog x).State) (sel : p ∈ g.ports)
    (same : g.ports = {i}) (need : g.need = 1)
    (hh : ns l = ns (ls i) ∧ nc l = nc (ls i) + (if g.take then 1 else 0) ∧ no l = max (no (ls i)) (nc (ls i)+1)) :
    let c' : LConfig (Prog x) := {c with status := .running st, obs := Function.update c.obs p (max (c.obs p) (c.consumed p + max g.need 1))}
    Counters (if g.take then {c' with queue := Function.update c.queue p (c.queue p-1), consumed := Function.update c.consumed p (c.consumed p+1)} else c') (Function.update ls i l) := by
  have he : p = i := by simpa [same] using sel
  subst p; dsimp only; intro j; specialize ct j; by_cases he : j = i
  · subst j; cases ht : g.take <;> simp_all [Function.update]
  · cases ht : g.take <;> simpa [Function.update,he,ht] using ct

private def fork (d : ℕ) : C (d := d) := .par ((List.finRange d).map fun i => .send i (.recv i 1 (.send i (.recv i 1 .done)))) .done

private inductive Shape (x : ChunkIO d) : LConfig (Prog x) → Prop where
  | asleep (c) (hs : c.status = .asleep) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | start (c) (hs : c.status = .running (Prog x).init) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | reset (c) (ctx) (hs : c.status = .running ⟨ctx,[.code (.resetCounters (fork d))],none⟩) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | spawn (c) (ctx) (hs : c.status = .running ⟨ctx,[.code (fork d)],none⟩) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | par (c) (ctx bs ls) (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls) : Shape x c
  | join (c) (ctx) (hs : c.status = .running ⟨ctx,[.code .done],none⟩) (ct : Counters c (fun _ => .exit)) : Shape x c
  | finish (c) (ctx) (hs : c.status = .running ⟨ctx,[],none⟩) (ct : Counters c (fun _ => .exit)) : Shape x c
  | completed (c) (o) (hs : c.status = .completed o) (ct : Counters c (fun _ => .exit)) : Shape x c

private def weight : Line → ℕ
  | .send₀ => 7 | .wait₁ => 6 | .take₁ => 5 | .send₁ => 4 | .wait₂ => 3 | .take₂ => 2 | .done => 1 | .exit => 0
private def remaining (ls : Fin d → Line) := ∑ i, weight (ls i)
private theorem decrease (ls : Fin d → Line) (i : Fin d) (l') (h : weight l' < weight (ls i)) :
    remaining (Function.update ls i l') < remaining ls := by
  apply Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa using h⟩
  by_cases he : j = i
  · subst j; simpa using h.le
  · simp [Function.update,he]

private inductive After (x : ChunkIO d) (n : ℕ) (z : LConfig (Prog x)) : Prop where
  | joined (ctx) (hs : z.status = .running ⟨ctx,[.code .done],none⟩) (ct : Counters z (fun _ => .exit))
  | parallel (ctx bs ls) (hs : z.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls)
      (lt : remaining ls < n) (ct : Counters z ls)

private theorem sendLine (ctx : Ctx d (Store d)) (i : Fin d) (l : Line) {p c' s}
    (h : bstep ctx (stk i l) = .send p c' s) :
    p = i ∧ ∃ l', s = stk i l' ∧ weight l' < weight l ∧ ns l' = ns l + 1 ∧ nc l' = nc l ∧ no l' = no l := by
  cases l <;> simp [bstep,stk,BStep.sendAt,takeN] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  · exact ⟨rfl,.wait₁,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,.wait₂,rfl,by decide,rfl,rfl,rfl⟩

private theorem testLine (ctx : Ctx d (Store d)) (i : Fin d) (l : Line) {g f}
    (h : bstep ctx (stk i l) = .block g f) :
    g.ports = {i} ∧ g.need = 1 ∧ ∃ l', (f i).2 = stk i l' ∧ weight l' < weight l ∧ ns l' = ns l ∧
      nc l' = nc l + (if g.take then 1 else 0) ∧ no l' = max (no l) (nc l+1) := by
  cases l <;> simp [bstep,stk,BStep.sendAt,takeN] at h
  all_goals obtain ⟨rfl,rfl⟩ := h
  · exact ⟨rfl,rfl,.take₁,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,.send₁,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,.take₂,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,.done,rfl,by decide,rfl,rfl,rfl⟩

private theorem parStep {x : ChunkIO d} {c z : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls)
    (step : c.opStep = some z) : After x (remaining ls) z := by
  let st : (Prog x).State := ⟨ctx,[.code .done],some bs⟩
  let out := fun (v : Ctx d (Store d)) => (v.store.result,v.store.pi)
  have instr : Dispatch ctx [.code .done] bs out ((Prog x).step st) := dispatch ..
  change c.status = .running st at hs
  simp only [LConfig.opStep,hs] at step
  generalize hi : (Prog x).step st = ins at instr step
  cases instr with
  | join hempty =>
    simp only [Option.some.injEq] at step; subst z; apply After.joined _ rfl
    intro i; have he := hempty _ (List.mem_of_getElem? (tr.pos i)); specialize ct i
    cases hh : ls i <;> simp [hh,stk] at he; simpa [hh] using ct
  | halt j hp =>
    obtain ⟨i,_,hh⟩ := picked tr hp; cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
  | tau j c' s hp =>
    obtain ⟨i,rfl,hh⟩ := picked tr hp
    cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
    obtain ⟨rfl,rfl⟩ := hh
    simp only [Option.some.injEq] at step; subst z
    apply After.parallel _ _ _ rfl (replace tr i .exit) (decrease ls i _ (by rw [hl]; decide))
    intro a; specialize ct a; by_cases eq : a = i
    · subst a; simpa [Function.update,hl,ns,nc,no] using ct
    · simpa [Function.update,eq] using ct
  | send j p c' s hp =>
    obtain ⟨i,rfl,hh⟩ := picked tr hp; obtain ⟨rfl,l',rfl,lt,hn⟩ := sendLine _ _ _ hh
    simp only [Option.some.injEq] at step; subst z
    exact After.parallel _ _ _ rfl (replace tr _ l') (decrease _ _ _ lt) (ctSend c ct _ l' hn _)
  | test gs sc _ success =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at step
    | some v =>
      obtain ⟨n,g,p⟩ := v; obtain ⟨mem,j,f,hp,hsc⟩ := success _ _ _ _ hf
      obtain ⟨i,rfl,hh⟩ := picked tr hp; obtain ⟨ports,need,l',hs',lt,counts⟩ := testLine _ _ _ hh
      have eq : p = i := by simpa [ports] using mem
      subst p
      have next := ctTest c ct i l' g i (sc n i) mem ports need counts
      rw [hs'] at hsc
      cases ht : g.take <;> simp [hf,ht] at step <;> subst z <;>
        apply After.parallel _ _ _ (congrArg Status.running hsc) (replace tr _ l') (decrease _ _ _ lt) _
      all_goals first | exact replace tr _ l' | simpa [ht] using next

private theorem initialTracks : Tracks (((List.finRange d).map fun i => Code.send i (.recv i 1 (.send i (.recv i 1 .done)))).map (fun b => [Frame.code b])) (fun _ => .send₀) := by
  constructor
  · simp
  · intro i; simp [stk,i.isLt]

private theorem stable {x : ChunkIO d} {c z : LConfig (Prog x)} (inv : Shape x c) (h : LStep _ c z) : Shape x z := by
  cases h with
  | wake hw =>
    cases inv with
    | asleep _ ct => exact Shape.start _ rfl ct
    | _ => simp_all
  | deliver i _ =>
    cases inv with
    | asleep hs ct => exact Shape.asleep _ hs ct
    | start hs ct => exact Shape.start _ hs ct
    | reset ctx hs ct => exact Shape.reset _ ctx hs ct
    | spawn ctx hs ct => exact Shape.spawn _ ctx hs ct
    | par ctx bs ls hs tr ct => exact Shape.par _ ctx bs ls hs tr ct
    | join ctx hs ct => exact Shape.join _ ctx hs ct
    | finish ctx hs ct => exact Shape.finish _ ctx hs ct
    | completed o hs ct => exact Shape.completed _ o hs ct
  | op _ op =>
    cases inv with
    | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
    | start hs ct =>
      simp only [LConfig.opStep,hs] at op
      change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.reset _ _ rfl ct
    | reset ctx hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.spawn _ _ rfl ct
    | spawn ctx hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.par _ _ _ _ rfl initialTracks ct
    | par _ _ _ hs tr ct =>
      cases parStep hs tr ct op with
      | joined ctx hs ct => exact Shape.join _ ctx hs ct
      | parallel ctx bs ls hs tr _ ct => exact Shape.par _ ctx bs ls hs tr ct
    | join _ hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.finish _ _ rfl ct
    | finish _ hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.completed _ _ rfl ct

private theorem invariant {x : ChunkIO d} {c : LConfig (Prog x)} (h : LReach _ c) : Shape x c := by
  induction h with
  | refl => exact Shape.asleep _ rfl (fun _ => ⟨rfl,rfl,rfl⟩)
  | tail _ step ih => exact stable ih step

/-- A stronger version of the counting case of Lemma 19(1): at return each
individual port, not just their sum, has sent and consumed exactly twice. -/
theorem completed {x : ChunkIO d} {c : LConfig (chunkProg d .counting x)} (reach : LReach _ c)
    (done : c.status.isDone = true) (i : Fin d) : c.sent i = 2 ∧ c.consumed i = 2 := by
  cases invariant reach with
  | completed _ _ ct => exact ⟨(ct i).1,(ct i).2.1⟩
  | _ => simp_all [Status.isDone]

theorem localCond1 (x : ChunkIO d) : LocalCond1 (chunkProg d .counting x) := by
  intro c h hd; exact Finset.sum_congr rfl fun i _ => (completed h hd i).1.trans (completed h hd i).2.symm

private theorem touchPar {x : ChunkIO d} {c : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls)
    {p} (touch : c.Touches p) : c.sent p + c.consumed p < 4 := by
  let st : (Prog x).State := ⟨ctx,[.code .done],some bs⟩
  change c.status = .running st at hs
  have instr : Dispatch ctx [.code .done] bs (fun v => (v.store.result,v.store.pi)) ((Prog x).step st) := dispatch ..
  simp only [LConfig.Touches,hs] at touch
  generalize hi : (Prog x).step st = ins at instr touch
  cases instr with
  | tau | halt | join => contradiction
  | send j i c' s hp =>
    change i = p at touch; subst p
    obtain ⟨b,_,hh⟩ := picked tr hp; obtain ⟨rfl,_,_,_⟩ := sendLine _ _ _ hh
    rw [(ct i).1,(ct i).2.1]; cases hl : ls i <;> first | decide | simp [hl,bstep,stk,takeN,BStep.sendAt] at hh
  | test gs sc guards _ =>
    obtain ⟨g,hm,mem⟩ := touch; obtain ⟨j,f,hp⟩ := guards g hm
    obtain ⟨i,_,hh⟩ := picked tr hp
    obtain ⟨ports,_,_⟩ := testLine _ _ _ hh
    have eq : p = i := by simpa [ports] using mem
    subst p; rw [(ct i).1,(ct i).2.1]; cases hl : ls i <;> first | decide | simp [hl,bstep,stk,takeN,BStep.sendAt] at hh

private theorem touchLt {x : ChunkIO d} {c : LConfig (Prog x)} (hr : LReach _ c) {p}
    (h : c.Touches p) : c.sent p + c.consumed p < 4 := by
  cases invariant hr with
  | par _ _ _ hs tr ct => exact touchPar hs tr ct h
  | asleep hs _ | completed _ hs _ => simp [LConfig.Touches,hs] at h
  | start hs _ | spawn _ hs _ | reset _ hs _ | join _ hs _ | finish _ hs _ =>
    rw [LConfig.Touches,hs] at h; exact h.elim

/-- Once the four operations at a Counting port are spent, even a successful
test belonging to another parallel branch cannot inspect that port. -/
theorem spentTerminated {x : ChunkIO d} {c : LConfig (Prog x)} (hr : LReach _ c) (i : Fin d)
    (spent : c.sent i + c.consumed i = 4) : PortTerminated _ c i := by
  intro a path z op touch
  have hl : 4 ≤ a.sent i + a.consumed i := by
    clear touch op z
    induction path with
    | refl => omega
    | tail _ step ih =>
      cases step with
      | wake | deliver => exact ih
      | op _ op => rcases localOpCount op i with eq|⟨eq,_⟩ <;> omega
  exact (Nat.not_lt_of_ge hl) (touchLt (hr.trans path) touch)

private theorem liveAt {x : ChunkIO d} {c : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls)
    (i : Fin d) (live : ls i ≠ .exit) (avail : 0 < c.queue i) : ∃ z, c.opStep = some z := by
  let st : (Prog x).State := ⟨ctx,[.code .done],some bs⟩
  change c.status = .running st at hs
  have instr : Dispatch ctx [.code .done] bs (fun v => (v.store.result,v.store.pi)) ((Prog x).step st) := dispatch ..
  simp only [LConfig.opStep,hs]; generalize hi : (Prog x).step st = ins at instr ⊢
  cases instr with
  | join | send | tau | halt => exact ⟨_,rfl⟩
  | test gs sc _ _ =>
    have hp : Pick ctx bs i.val (bstep ctx (stk i (ls i))) := ⟨_,tr.pos i,rfl⟩
    have hnf : bstep ctx (stk i (ls i)) ≠ .finished := by cases hl : ls i <;> simp_all [stk,bstep,takeN,BStep.sendAt]
    obtain ⟨g,f,h,hg⟩ := testCovers (ctx := ctx) (bs := bs) (main := [.code .done]) (out := fun v => (v.store.result,v.store.pi)) hi hp hnf
    obtain ⟨ports,need,_⟩ := testLine _ _ _ h
    have ok := readyGuard g hg c.queue i (by simp [ports]) (by rw [need]; omega) 0
    cases hf : fireFrom c.queue gs 0 with
    | none => contradiction
    | some v => obtain ⟨n,g,p⟩ := v; cases ht : g.take <;> simp [hf,ht]

private theorem disabled {x : ChunkIO d} {c : LConfig (Prog x)} (h : c.opStep = none) : c.enabled = false := by
  unfold LConfig.opStep at h; unfold LConfig.enabled; repeat' split at h
  all_goals simp_all

private theorem obsLedger {O : Type} {P : NodeProg d O} {c : LConfig P} (hr : LReach P c) (p : Fin d) :
    c.obs p ≤ c.consumed p + c.queue p := by
  induction hr with
  | refl => exact le_rfl
  | @tail c z _ st ih =>
    cases st with
    | wake => exact ih
    | deliver q _ => dsimp only; by_cases he : p = q <;> simp_all [Function.update] <;> omega
    | op z op =>
      unfold LConfig.opStep at op; repeat' split at op
      all_goals first | contradiction | (cases op; exact ih) | skip
      all_goals cases op; dsimp only
      all_goals rename_i i hf _
      all_goals have len := PulseAccounting.firedLength hf
      all_goals by_cases he : p = i <;> simp_all [Function.update] <;> omega

private def Allowed {x : ChunkIO d} (feed : Bool) (a b : LConfig (Prog x)) :=
  a.opStep = some b ∨ feed = true ∧ LStep _ a b
private abbrev Walk {x : ChunkIO d} (feed : Bool) := Relation.ReflTransGen (Allowed (x := x) feed)
private def Goal {x : ChunkIO d} (feed : Bool) (target : ℕ) (i : Fin d) (c : LConfig (Prog x)) : Prop :=
  if feed then c.sent i + c.consumed i = 4 else target ≤ c.consumed i

private theorem obsMono {U : Type} {P : NodeProg d U} {c z : LConfig P} (op : c.opStep = some z) (i : Fin d) :
    c.obs i ≤ z.obs i := by
  unfold LConfig.opStep at op; repeat' split at op
  all_goals first | contradiction | (cases op; exact le_rfl) | (cases op; dsimp only; simp [Function.update]; split <;> simp_all)

private theorem parGoal {x : ChunkIO d} (feed : Bool) (target : ℕ) (small : target ≤ 2) (i : Fin d)
    {c : LConfig (Prog x)} {ctx bs ls} (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩)
    (tr : Tracks bs ls) (ct : Counters c ls) (hr : LReach _ c) (bound : feed = false → target ≤ c.obs i) :
    ∃ z, Walk feed c z ∧ Goal feed target i z := by
  classical
  by_cases stop : Goal feed target i c
  · exact ⟨c,.refl,stop⟩
  have live : ls i ≠ .exit := by
    intro h; have hc := ct i; cases feed <;> simp_all [Goal,ns,nc,no]
  obtain ⟨a,z,path,op,hs',ct',hr',bd'⟩ : ∃ (a z : LConfig (Prog x)), Walk feed c a ∧ a.opStep = some z ∧
      a.status = c.status ∧ Counters a ls ∧ LReach _ a ∧ (feed = false → target ≤ a.obs i) := by
    cases he : c.opStep with
    | some z => exact ⟨c,z,.refl,he,rfl,ct,hr,bound⟩
    | none =>
      have mustFeed : feed = true := by
        cases feed with
        | true => rfl
        | false =>
          have ledger := obsLedger hr i; have bd := bound rfl
          have neg : ¬ target ≤ c.consumed i := stop
          obtain ⟨z,h⟩ := liveAt hs tr i live (by omega)
          rw [he] at h; contradiction
      let a : LConfig (Prog x) := {c with queue := Function.update c.queue i (c.queue i+1)}
      have st : LStep _ c a := .deliver _ i (disabled he)
      have avail : 0 < a.queue i := by simp [a]
      obtain ⟨z,hz⟩ := liveAt (c := a) hs tr i live avail
      exact ⟨a,z,.single (Or.inr ⟨mustFeed,st⟩),hz,rfl,ct,hr.tail st,bound⟩
  have path' : Walk feed c z := path.tail (Or.inl op)
  cases parStep (hs'.trans hs) tr ct' op with
  | joined ctx hy ctZ =>
    refine ⟨z,path',?_⟩
    have hc := ctZ i; cases feed <;> simp_all [Goal,ns,nc]
  | parallel ctx' bs' ls' hz trZ lt ctZ =>
    obtain ⟨y,rest,good⟩ := parGoal feed target small i hz trZ ctZ (hr'.tail (.op _ _ op))
      (fun h => (bd' h).trans (obsMono op i))
    exact ⟨y,path'.trans rest,good⟩
termination_by remaining ls

private theorem drainedOfWalk {x : ChunkIO d} {c z : LConfig (Prog x)} (h : Walk false c z) :
    Relation.ReflTransGen (fun a b : LConfig (Prog x) => a.opStep = some b) c z := by
  induction h with
  | refl => exact .refl
  | tail _ mv ih => exact ih.tail (by simpa [Allowed] using mv)

theorem localCond3 (x : ChunkIO d) : LocalCond3 (chunkProg d .counting x) := by
  intro c hr i
  cases invariant hr with
  | par ctx bs ls hs tr ct =>
    have h := (ct i).2.2
    have b : c.obs i ≤ 2 := by rw [h]; cases ls i <;> decide
    obtain ⟨z,path,ok⟩ := parGoal false (c.obs i) b i hs tr ct hr (fun _ => le_rfl)
    exact ⟨z,drainedOfWalk path,ok⟩
  | _ => refine ⟨c,.refl,?_⟩; rename_i ct; have h := ct i; simp_all [ns,no,nc]

private def CanSpend {x : ChunkIO d} (i : Fin d) (c : LConfig (Prog x)) :=
  ∃ z, Relation.ReflTransGen (LStep _) c z ∧ z.sent i + z.consumed i = 4

private theorem realWalk {x : ChunkIO d} {c z : LConfig (Prog x)} (h : Walk true c z) : Relation.ReflTransGen (LStep _) c z := by
  induction h with
  | refl => exact .refl
  | tail _ mv ih => exact ih.tail (mv.elim (LStep.op _ _) (·.2))

private theorem viaOp {x : ChunkIO d} {i : Fin d} {c z : LConfig (Prog x)} (h : c.opStep = some z)
    (rest : CanSpend i z) : CanSpend i c := by
  obtain ⟨y,path,done⟩ := rest; exact ⟨y,path.head (.op _ _ h),done⟩

private theorem canSpawn {x : ChunkIO d} {c : LConfig (Prog x)} {ctx}
    (hs : c.status = .running ⟨ctx,[.code (fork d)],none⟩) (ct : Counters c (fun _ => .send₀))
    (hr : LReach _ c) (i : Fin d) : CanSpend i c := by
  let bs := ((List.finRange d).map fun i => Code.send i (.recv i 1 (.send i (.recv i 1 .done)))).map (fun b => [Frame.code (S := Store d) b])
  let z : LConfig (Prog x) := {c with status := .running ⟨ctx,[.code .done],some bs⟩}
  have op : c.opStep = some z := by rw [LConfig.opStep,hs]; rfl
  apply viaOp op
  obtain ⟨y,path,done⟩ := parGoal (c := z) true 0 (by decide) i rfl initialTracks ct (hr.tail (.op _ _ op)) (by simp)
  refine ⟨y,?_,done⟩
  exact realWalk path

private theorem canReset {x : ChunkIO d} {c : LConfig (Prog x)} {ctx}
    (hs : c.status = .running ⟨ctx,[.code (.resetCounters (fork d))],none⟩) (ct : Counters c (fun _ => .send₀))
    (hr : LReach _ c) (i : Fin d) : CanSpend i c := by
  let z : LConfig (Prog x) := {c with status := .running ⟨{ctx with sig := fun _ => 0, rho := fun _ => 0},[.code (fork d)],none⟩}
  have op : c.opStep = some z := by rw [LConfig.opStep,hs]; rfl
  exact viaOp op (canSpawn (c := z) rfl ct (hr.tail (.op _ _ op)) i)

private theorem canStart {x : ChunkIO d} {c : LConfig (Prog x)} (hs : c.status = .running (Prog x).init)
    (ct : Counters c (fun _ => .send₀)) (hr : LReach _ c) (i : Fin d) : CanSpend i c := by
  let z : LConfig (Prog x) := {c with status := .running ⟨⟨Store.fresh x,fun _ => 0,fun _ => 0⟩,[.code (.resetCounters (fork d))],none⟩}
  have op : c.opStep = some z := by rw [LConfig.opStep,hs]; rfl
  exact viaOp op (canReset (c := z) rfl ct (hr.tail (.op _ _ op)) i)

private theorem canSpend {x : ChunkIO d} {c : LConfig (Prog x)} (hr : LReach _ c) (i : Fin d) : CanSpend i c := by
  cases invariant hr with
  | par ctx bs ls hs tr ct =>
    obtain ⟨y,path,done⟩ := parGoal true 0 (by decide) i hs tr ct hr (by simp)
    exact ⟨y,realWalk path,done⟩
  | spawn _ hs ct => exact canSpawn hs ct hr i
  | reset _ hs ct => exact canReset hs ct hr i
  | start hs ct => exact canStart hs ct hr i
  | asleep hs ct =>
    have h := LStep.wake c hs
    obtain ⟨z,path,done⟩ := canStart (c := {c with status := .running (Prog x).init}) rfl ct (hr.tail h) i
    exact ⟨z,path.head h,done⟩
  | _ => refine ⟨c,.refl,?_⟩; rename_i ct; have h := ct i; simp_all [ns,nc]

theorem localCond2 (x : ChunkIO d) : LocalCond2 (chunkProg d .counting x) 4 := by
  intro c hr i; refine ⟨?_,spentTerminated hr i⟩; intro term
  obtain ⟨z,path,done⟩ := canSpend hr i
  suffices z.sent i + z.consumed i = c.sent i + c.consumed i by omega
  clear done; induction path with
  | refl => rfl
  | tail before st ih =>
    cases st with
    | wake | deliver => exact ih
    | op z op => rcases localOpCount op i with eq|⟨_,touch⟩; exact eq.trans ih; exact (term _ before _ op touch).elim

/-- The entire Counting case of Lemma 19, for arbitrary local pulse deliveries.
No pairing or graph hypothesis is necessary for this program. -/
theorem conditions (x : ChunkIO d) : LocalCond1 (chunkProg d .counting x) ∧ LocalCond2 (chunkProg d .counting x) 4 ∧
    LocalCond3 (chunkProg d .counting x) := ⟨localCond1 x,localCond2 x,localCond3 x⟩

end EulerianLE.CountingChunk

namespace EulerianLE.CheckProbe
variable {d : ℕ}

def ends (W : Pairs d) := W.flatMap fun a => [a.1,a.2]

/-- At a probe-loop boundary the arcs form a partial matching on exactly the
non-counting ports. Their directions record which ports have sent or received. -/
structure Ledger (s : Store d) (σ ρ : Fin d → ℕ) : Prop where
  balanced : ∑ p, σ p = ∑ p, ρ p
  disjoint : (ends s.W).Nodup
  classified : ∀ p, p ∈ ends s.W ↔ s.pcls p = .nonCounting
  sent : ∀ p, σ p = if s.pcls p = .counting ∨ p ∈ s.W.map Prod.fst then 2 else 0
  consumed : ∀ p, ρ p = if s.pcls p = .counting ∨ p ∈ s.W.map Prod.snd then 2 else 0

theorem initial (x : ChunkIO d) : Ledger (Store.fresh x) (fun _ => 0) (fun _ => 0) := by
  constructor <;> simp [Store.fresh,ends]

private theorem inEnds {s : Store d} {p : Fin d} : p ∈ ends s.W ↔ p ∈ s.W.map Prod.fst ∨ p ∈ s.W.map Prod.snd := by
  simp only [ends,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_map]
  constructor
  · rintro ⟨a,ha,h|h⟩; exact Or.inl ⟨a,ha,h.symm⟩; exact Or.inr ⟨a,ha,h.symm⟩
  · rintro (⟨a,ha,h⟩|⟨a,ha,h⟩); exact ⟨a,ha,Or.inl h.symm⟩; exact ⟨a,ha,Or.inr h.symm⟩

private theorem freshPort {s : Store d} {σ ρ} (l : Ledger s σ ρ) {p} (hp : s.pcls p = .unclassified) :
    p ∉ ends s.W ∧ p ∉ s.W.map Prod.fst ∧ p ∉ s.W.map Prod.snd ∧ σ p = 0 ∧ ρ p = 0 := by
  have h : p ∉ ends s.W := by rw [l.classified,hp]; decide
  have ⟨a,b⟩ := not_or.mp (mt inEnds.mpr h)
  exact ⟨h,a,b,by simp [l.sent,hp,a],by simp [l.consumed,hp,b]⟩

/-- The store update after the two sends on `i` and two receives on `j`.
The probed flag was set before the sends in `probeIter`. -/
def mark (s : Store d) (i j : Fin d) : Store d :=
  let t := {s with probed := Function.update s.probed i true}
  if j=i then {t with pcls := Function.update t.pcls i .counting} else
    {t with pcls := Function.update (Function.update t.pcls i .nonCounting) j .nonCounting, W := t.W ++ [(i,j)]}

theorem advance {s : Store d} {σ ρ} (l : Ledger s σ ρ) (i j : Fin d)
    (hi : s.pcls i = .unclassified) (hj : s.pcls j = .unclassified) :
    Ledger (mark s i j) (Function.update σ i (σ i+2)) (Function.update ρ j (ρ j+2)) := by
  obtain ⟨ni,fi,ti,si,ri⟩ := freshPort l hi; obtain ⟨nj,fj,tj,sj,rj⟩ := freshPort l hj
  have balance : ∑ p, Function.update σ i (σ i+2) p = ∑ p, Function.update ρ j (ρ j+2) p := by
    have a : ∀ (f : Fin d → ℕ) (q : Fin d), ∑ p, Function.update f q (f q+2) p = (∑ p, f p)+2 := by
      intro f q; rw [Finset.sum_update_of_mem (Finset.mem_univ q),← Finset.sum_erase_add _ f (Finset.mem_univ q),Finset.sdiff_singleton_eq_erase]; omega
    rw [a,a,l.balanced]
  by_cases eq : j=i
  · subst j; constructor
    · exact balance
    · exact (by simpa [mark] using l.disjoint)
    · intro p; by_cases h : p=i <;> simp_all [mark,Function.update,l.classified]
    · intro p; by_cases h : p=i <;> simp_all [mark,Function.update,l.sent]
    · intro p; by_cases h : p=i <;> simp_all [mark,Function.update,l.consumed]
  · constructor
    · exact balance
    · have add : ends ((s.W) ++ [(i,j)]) = ends s.W ++ [i,j] := by simp [ends]
      change (ends (mark s i j).W).Nodup; simp only [mark,eq,↓reduceIte,add]
      apply List.nodup_append.mpr; refine ⟨l.disjoint,by simp [Ne.symm eq],?_⟩
      intro a ha b hb; intro eq'; subst b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb; rcases hb with rfl|rfl; exact ni ha; exact nj ha
    · intro p; have add : ends (mark s i j).W = ends s.W ++ [i,j] := by simp [mark,eq,ends]
      rw [add]; by_cases a : p=i <;> by_cases b : p=j <;> simp_all [mark,Function.update,l.classified]
    · intro p; by_cases a : p=i <;> by_cases b : p=j <;> simp_all [mark,Function.update,l.sent]
    · intro p; by_cases a : p=i <;> by_cases b : p=j <;> simp_all [mark,Function.update,l.consumed]

theorem decreases (s : Store d) (i j : Fin d) (hi : s.pcls i = .unclassified) :
    (unclassifiedSet (mark s i j)).card < (unclassifiedSet s).card := by
  apply Finset.card_lt_card
  have sub : unclassifiedSet (mark s i j) ⊆ unclassifiedSet s := by
    intro p h; by_cases a : p=i <;> by_cases b : p=j <;> by_cases c : j=i <;> simp_all [mark,unclassifiedSet,Function.update]
  apply (Finset.ssubset_iff_of_subset sub).mpr
  exact ⟨i,by simp [unclassifiedSet,hi],by by_cases h : j=i <;> simp [mark,unclassifiedSet,h,Function.update,Ne.symm]⟩

theorem atMostTwo {s : Store d} {σ ρ} (l : Ledger s σ ρ) (p) : σ p ≤ 2 ∧ ρ p ≤ 2 := by simp [l.sent,l.consumed]; split_ifs <;> decide

private theorem separated (W : Pairs d) (nd : (ends W).Nodup) : ∀ p ∈ W.map Prod.fst, p ∉ W.map Prod.snd := by
  induction W with
  | nil => simp
  | cons a W ih =>
    change (a.1::a.2::ends W).Nodup at nd; simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    intro p p1 p2; simp only [List.map_cons,List.mem_cons] at p1 p2
    rcases p1 with rfl|p1 <;> rcases p2 with e|p2
    · exact nd.1.1 e
    · exact nd.1.2 ((inEnds (s := {Store.fresh (.none,[]) with W := W})).mpr (Or.inr p2))
    · subst p; exact nd.2.1 ((inEnds (s := {Store.fresh (.none,[]) with W := W})).mpr (Or.inl p1))
    · exact ih nd.2.2 _ p1 p2

theorem twoUsed {s : Store d} {σ ρ} (l : Ledger s σ ρ) (finished : firstUnclassified s = none) (localLeader : anyCounting s = false) :
    ∀ p, σ p + ρ p = 2 := by
  intro p; have nu := List.find?_eq_none.mp finished p (List.mem_finRange p)
  have nc : s.pcls p ≠ .counting := by have a := List.any_eq_false.mp localLeader p (List.mem_finRange p); simpa using a
  have act : s.pcls p = .nonCounting := by cases h : s.pcls p <;> simp_all
  obtain first|second := inEnds.mp ((l.classified p).mpr act)
  · have notBoth := separated _ l.disjoint _ first; simp [l.sent,l.consumed,nc,first,notBoth]
  · have notBoth : p ∉ s.W.map Prod.fst := fun h => separated _ l.disjoint _ h second; simp [l.sent,l.consumed,nc,second,notBoth]

end EulerianLE.CheckProbe

namespace EulerianLE.CheckCycles
open CheckProbe
variable {d : ℕ}

/-- Keep matching edges and probe arcs in separate relations: the same pair
can occur in both and then forms a genuine two-edge cycle. -/
def Edge (M : Pairs d) (p q : Fin d) := (p,q) ∈ M ∨ (q,p) ∈ M

theorem lookupSound {M : Pairs d} {p q} (hit : otherEnd M p = some q) : Edge M p q := by
  induction M with
  | nil => contradiction
  | cons a M ih => obtain ⟨i,j⟩ := a; by_cases hi : i=p
                   · simp [otherEnd,List.findSome?,hi] at hit; subst i; subst j; exact Or.inl List.mem_cons_self
                   · by_cases hj : j=p
                     · simp [otherEnd,List.findSome?,hi,hj] at hit; subst j; subst i; exact Or.inr List.mem_cons_self
                     · obtain h|h := ih (by simpa [otherEnd,List.findSome?,hi,hj] using hit)
                       exact Or.inl (List.mem_cons_of_mem _ h); exact Or.inr (List.mem_cons_of_mem _ h)

private theorem leftIn {M : Pairs d} {p q} (edge : Edge M p q) : p ∈ ends M := by
  rcases edge with h|h <;> apply List.mem_flatMap.mpr
  · exact ⟨_,h,by simp⟩
  · exact ⟨_,h,by simp⟩

theorem lookup {M : Pairs d} {p q} (nd : (ends M).Nodup) (edge : Edge M p q) : otherEnd M p = some q := by
  induction M with
  | nil => simp [Edge] at edge
  | cons a M ih =>
    obtain ⟨i,j⟩ := a; change (i::j::ends M).Nodup at nd; simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    rcases edge with h|h <;> rcases List.mem_cons.mp h with eq|h
    · cases eq; simp [otherEnd,List.findSome?]
    · have e : Edge M p q := Or.inl h; have no := leftIn e
      have h1 : i ≠ p := by rintro rfl; exact nd.1.2 no
      have h2 : j ≠ p := by rintro rfl; exact nd.2.1 no
      simpa [otherEnd,List.findSome?,h1,h2] using ih nd.2.2 e
    · cases eq; simp [otherEnd,List.findSome?,nd.1.1]
    · have e : Edge M p q := Or.inr h; have no := leftIn e
      have h1 : i ≠ p := by rintro rfl; exact nd.1.2 no
      have h2 : j ≠ p := by rintro rfl; exact nd.2.1 no
      simpa [otherEnd,List.findSome?,h1,h2] using ih nd.2.2 e

theorem reverseLookup {M : Pairs d} {p q} (nd : (ends M).Nodup) (hit : otherEnd M p = some q) : otherEnd M q = some p :=
  lookup nd (Or.symm (lookupSound hit))

/-- One matched edge and then one W edge per traversal step. The accumulator
is represented explicitly, so `gammaCycle` need not return a sorted list. -/
inductive Tour (M W : Pairs d) (root : Fin d) : Fin d → List (Fin d) → Prop where
  | close {x y} : Edge M x y → Edge W y root → Tour M W root x [y,x]
  | more {x y z vs} : Edge M x y → Edge W y z → Tour M W root z vs → Tour M W root x (vs ++ [y,x])

private theorem witness (M W : Pairs d) (p : Fin d) (fuel : ℕ) (x : Fin d) (acc vs : List (Fin d))
    (ok : cycleAux M W p fuel x acc = some vs) : ∃ walk, Tour M W p x walk ∧ vs = walk ++ acc := by
  induction fuel generalizing x acc vs with
  | zero => contradiction
  | succ n ih =>
    simp only [cycleAux] at ok
    cases hm : otherEnd M x with
    | none => simp [hm] at ok
    | some y =>
      cases hw : otherEnd W y with
      | none => simp [hm,hw] at ok
      | some z =>
        by_cases eq : z=p
        · subst z; simp [hm,hw] at ok; exact ⟨_,.close (lookupSound hm) (lookupSound hw),ok.symm⟩
        · obtain ⟨walk,t,h⟩ := ih _ _ _ (by simpa [hm,hw,eq] using ok)
          exact ⟨_,.more (lookupSound hm) (lookupSound hw) t,by simpa using h⟩

theorem reported {M W : Pairs d} {p vs} (hit : gammaCycle M W p = some vs) : Tour M W p p vs := by
  obtain ⟨walk,t,e⟩ := witness M W p (d+1) p [] vs hit; simpa [e] using t

inductive Connected (M W : Pairs d) : Fin d → Fin d → Prop where
  | refl (p) : Connected M W p p
  | matchEdge {p q} : Edge M p q → Connected M W p q
  | arc {p q} : Edge W p q → Connected M W p q
  | symm {p q} : Connected M W p q → Connected M W q p
  | trans {p q r} : Connected M W p q → Connected M W q r → Connected M W p r

private theorem fromRoot {M W root x vs} (t : Tour (d := d) M W root x vs) : ∀ p ∈ vs, Connected M W x p := by
  induction t with
  | close m _ => intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl; exact .matchEdge m; exact .refl _
  | more m w _ ih =>
    intro p hp; simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with h|rfl|rfl
    · exact (.matchEdge m : Connected _ _ _ _).trans ((Connected.arc w).trans (ih p h))
    · exact .matchEdge m
    · exact .refl _

private theorem startMem {M W root x vs} (t : Tour (d := d) M W root x vs) : x ∈ vs := by cases t <;> simp

private theorem partnerM {M W root x vs} (t : Tour (d := d) M W root x vs) : ∀ p ∈ vs, ∃ q ∈ vs, Edge M p q := by
  induction t with
  | close m _ => intro p hp; simp at hp; rcases hp with rfl|rfl; exact ⟨_,by simp,Or.symm m⟩; exact ⟨_,by simp,m⟩
  | more m _ _ ih =>
    intro p hp; simp at hp; rcases hp with h|rfl|rfl
    · obtain ⟨q,hq,e⟩ := ih p h; exact ⟨q,by simp [hq],e⟩
    · exact ⟨_,by simp,Or.symm m⟩
    · exact ⟨_,by simp,m⟩

private theorem partnerW {M W root x vs} (t : Tour (d := d) M W root x vs) :
    (∃ q ∈ vs, Edge W root q) ∧ ∀ p ∈ vs, p=x ∨ ∃ q ∈ root::vs, Edge W p q := by
  induction t with
  | close _ w =>
    refine ⟨⟨_,by simp,Or.symm w⟩,?_⟩; intro p hp; simp at hp; rcases hp with rfl|rfl
    · exact Or.inr ⟨_,by simp,w⟩
    · exact Or.inl rfl
  | @more x y z vs m w t ih =>
    obtain ⟨⟨q,hq,eq⟩,inside⟩ := ih; refine ⟨⟨q,by simp [hq],eq⟩,?_⟩; intro p hp; simp at hp
    rcases hp with h|rfl|rfl
    · rcases inside p h with rfl|⟨v,hv,e⟩
      · exact Or.inr ⟨_,by simp,Or.symm w⟩
      · exact Or.inr ⟨v,by simpa only [List.mem_cons,List.mem_append] using (show v=root ∨ v∈vs ∨ v∈[y,x] from (List.mem_cons.mp hv).imp_right Or.inl),e⟩
    · exact Or.inr ⟨z,by simp [startMem t],w⟩
    · exact Or.inl rfl

/-- Each report is a whole connected component, perfectly paired internally
by both colors. No converse or simplicity theorem for the traversal needed. -/
structure Support (M W : Pairs d) (vs : List (Fin d)) : Prop where
  inside : ∀ p ∈ vs, ∀ q ∈ vs, Connected M W p q
  matched : ∀ p ∈ vs, ∃ q ∈ vs, Edge M p q
  probed : ∀ p ∈ vs, ∃ q ∈ vs, Edge W p q

theorem support {M W : Pairs d} {p vs} (hit : gammaCycle M W p = some vs) : p ∈ vs ∧ Support M W vs := by
  have t := reported hit; refine ⟨startMem t,fun a ha b hb => (fromRoot t a ha).symm.trans (fromRoot t b hb),partnerM t,?_⟩
  intro a ha; rcases (partnerW t).2 a ha with rfl|⟨q,hq,e⟩; exact (partnerW t).1
  exact ⟨q,(List.mem_cons.mp hq).elim (fun eq => eq ▸ startMem t) id,e⟩

private theorem closedEdge {M : Pairs d} {vs : List (Fin d)} (nd : (ends M).Nodup)
    (perfect : ∀ p ∈ vs, ∃ q ∈ vs, Edge M p q) {p q} (e : Edge M p q) : p ∈ vs ↔ q ∈ vs := by
  have one {a b} (ed : Edge M a b) (ha : a ∈ vs) : b ∈ vs := by
    obtain ⟨v,hv,ev⟩ := perfect a ha; have h := (lookup nd ed).symm.trans (lookup nd ev); cases h; exact hv
  exact ⟨one e,one (Or.symm e)⟩

theorem closed {M W : Pairs d} {vs : List (Fin d)} (nd : (ends M).Nodup) (nw : (ends W).Nodup) (s : Support M W vs)
    {p q} (con : Connected M W p q) : p ∈ vs ↔ q ∈ vs := by
  induction con with
  | refl => rfl
  | matchEdge e => exact closedEdge nd s.matched e
  | arc e => exact closedEdge nw s.probed e
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

private def report (M W : Pairs d) (p : Fin d) := (gammaCycle M W p).bind fun vs =>
  if vs.all (fun q => decide (p ≤ q)) then some vs else none

private theorem reportSpec {M W : Pairs d} {p vs} (h : report M W p = some vs) :
    p ∈ vs ∧ Support M W vs ∧ ∀ q ∈ vs, p ≤ q := by
  unfold report at h; cases he : gammaCycle M W p with
  | none => simp [he] at h
  | some l => simp only [he,Option.bind_some] at h; split at h
              · rename_i ok; cases h; obtain ⟨mem,s⟩ := support he; exact ⟨mem,s,by simpa using ok⟩
              · contradiction

theorem distinctReports {M W : Pairs d} (nd : (ends M).Nodup) (nw : (ends W).Nodup) :
    (gammaCycles M W).Pairwise List.Disjoint := by
  suffices ∀ xs : List (Fin d), xs.Nodup → (xs.filterMap (report M W)).Pairwise List.Disjoint from this _ (List.nodup_finRange _)
  intro xs hn; induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hn; cases hp : report M W p with
    | none => simpa [List.filterMap,hp] using ih tail
    | some a =>
      simp only [List.filterMap,hp,List.pairwise_cons]; refine ⟨?_,ih tail⟩
      intro b hb x ha hx; obtain ⟨q,hq,hb⟩ := List.mem_filterMap.mp hb
      obtain ⟨pa,sa,ma⟩ := reportSpec hp; obtain ⟨qb,sb,mb⟩ := reportSpec hb
      have qa := (closed nd nw sa (sb.inside x hx q qb)).mp ha
      have pb := (closed nd nw sb (sa.inside x ha p pa)).mp hx
      exact fresh ((le_antisymm (ma _ qa) (mb _ pb)).symm ▸ hq)

theorem supportOfMem {M W : Pairs d} {vs} (h : vs ∈ gammaCycles M W) : Support M W vs ∧ ∃ p, p ∈ vs := by
  change vs ∈ (List.finRange d).filterMap (report M W) at h
  obtain ⟨p,_,hr⟩ := List.mem_filterMap.mp h; obtain ⟨mem,s,_⟩ := reportSpec hr
  exact ⟨s,⟨p,mem⟩⟩

end EulerianLE.CheckCycles

namespace EulerianLE.CheckOrient
open CheckProbe CheckCycles
variable {d : ℕ}

private theorem separate (M : Pairs d) : (ends M).Perm (M.map Prod.fst ++ M.map Prod.snd) := by
  induction M with
  | nil => rfl
  | cons a M ih => exact (ih.cons _ |>.cons _).trans (List.perm_middle.symm.cons _)

private theorem rotate {α : Type} (xs : List α) : (xs.rotateLeft 1).Perm xs := by
  simp only [List.rotateLeft]; split
  · rfl
  · exact List.perm_append_comm.trans (by rw [List.take_append_drop])

/-- Rotation changes which head is paired with each tail but preserves every
endpoint, including multiplicity. No assumptions about the sort order. -/
theorem orientArcs (arcs : Pairs d) : (ends ((arcs.zip (arcs.rotateLeft 1)).map fun ab => (ab.1.2,ab.2.1))).Perm (ends arcs) := by
  have rot := rotate arcs; have len := rot.length_eq
  apply (separate _).trans; apply List.perm_append_comm.trans; apply List.Perm.trans _ (separate arcs).symm
  apply List.Perm.append
  · change (((arcs.zip (arcs.rotateLeft 1)).map _).map Prod.snd).Perm _
    have e := congrArg (List.map Prod.fst) (List.map_snd_zip (le_of_eq len)); simp only [List.map_map] at e ⊢
    exact (e ▸ rot.map Prod.fst : _)
  · have e := congrArg (List.map Prod.snd) (List.map_fst_zip (le_of_eq len.symm)); simp only [List.map_map] at e ⊢
    exact List.Perm.of_eq e

private theorem memEnds {M : Pairs d} {p} : p ∈ ends M ↔ ∃ q, Edge M p q := by
  constructor
  · intro h; obtain ⟨⟨a,b⟩,ha,mem⟩ := List.mem_flatMap.mp h; simp at mem; rcases mem with rfl|rfl
    exact ⟨_,Or.inl ha⟩; exact ⟨_,Or.inr ha⟩
  · rintro ⟨q,h|h⟩ <;> apply List.mem_flatMap.mpr <;> exact ⟨_,h,by simp⟩

private def restrict (M : Pairs d) (f : Fin d → Bool) := M.filter fun a => f a.1 && f a.2
private theorem restrictNodup (M : Pairs d) (f : Fin d → Bool) (nd : (ends M).Nodup) : (ends (restrict M f)).Nodup :=
  (show (restrict M f).Sublist M from List.filter_sublist).flatMap _ |>.nodup nd
private theorem restrictEdge {M : Pairs d} {f : Fin d → Bool} {p q} : Edge (restrict M f) p q ↔ Edge M p q ∧ f p ∧ f q := by
  simp only [Edge,restrict,List.mem_filter,Bool.and_eq_true]; aesop
private theorem restrictEnds {M : Pairs d} {f : Fin d → Bool} {p} : p ∈ ends (restrict M f) ↔ ∃ q, Edge M p q ∧ f p ∧ f q := by simp only [memEnds,restrictEdge]

private theorem unique {M : Pairs d} (nd : (ends M).Nodup) {p q r} (e : Edge M p q) (h : Edge M p r) : q=r :=
  Option.some.inj ((lookup nd e).symm.trans (lookup nd h))

/-- Reorient one support. Only its internal edges are removed. The two
internal perfect matchings need not have the same order or directions. -/
theorem orientPairing {M W : Pairs d} {vs : List (Fin d)} (hp : IsPairing M) (nw : (ends W).Nodup)
    (coveredM : ∀ p ∈ vs, ∃ q ∈ vs, Edge M p q) (coveredW : ∀ p ∈ vs, ∃ q ∈ vs, Edge W p q) : IsPairing (orientCycle M W vs) := by
  let outside := restrict M fun p => decide (p ∉ vs)
  let inside := restrict W fun p => decide (p ∈ vs)
  let arcs := inside.mergeSort lexLe
  have nm := hp.nodup_iff.mpr (List.nodup_finRange _)
  have inner (p : Fin d) : p ∈ ends inside ↔ p ∈ vs := by
    rw [show inside = _ from rfl,restrictEnds]; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_,_,h,_⟩ => h,fun h => by obtain ⟨q,hq,e⟩ := coveredW p h; exact ⟨q,e,h,hq⟩⟩
  have outer (p : Fin d) : p ∈ ends outside ↔ p ∉ vs := by
    change p ∈ ends (restrict M _) ↔ _; rw [restrictEnds]; simp only [decide_eq_true_eq]
    refine ⟨fun ⟨_,_,h,_⟩ => h,fun h => ?_⟩
    have present : p ∈ ends M := hp.mem_iff.mpr (List.mem_finRange p)
    obtain ⟨q,e⟩ := memEnds.mp present; refine ⟨q,e,h,?_⟩; intro hq
    obtain ⟨r,hr,er⟩ := coveredM q hq; exact h ((unique nm (Or.symm e) er).symm ▸ hr)
  have perm : (ends (orientCycle M W vs)).Perm (ends outside ++ ends inside) := by
    have hp' := (orientArcs arcs).trans (List.Perm.flatMap_right _ (List.mergeSort_perm inside lexLe))
    convert hp'.append_left (ends outside) using 1 <;> simp [orientCycle,outside,inside,arcs,ends,restrict,Bool.decide_and]
  apply perm.trans
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange d)).mpr
  · intro p; by_cases h : p ∈ vs <;> simp [inner,outer,h]
  · apply List.nodup_append.mpr; refine ⟨restrictNodup _ _ nm,restrictNodup _ _ nw,?_⟩
    intro p hp q hq e; subst q; exact (outer p |>.mp hp) (inner p |>.mp hq)

private theorem retained {M W : Pairs d} {a b} {vs : List (Fin d)} (e : Edge M a b) (ha : a ∉ vs) (hb : b ∉ vs) : Edge (orientCycle M W vs) a b := by
  rcases e with e|e
  · left; apply List.mem_append_left; exact List.mem_filter.mpr ⟨e,by simp [ha,hb]⟩
  · right; apply List.mem_append_left; exact List.mem_filter.mpr ⟨e,by simp [ha,hb]⟩

/-- `orientAll` folds over the *original* supports, not supports recomputed
after each repair. Their disjointness keeps both endpoints of every matching
edge needed by the remaining supports intact. -/
theorem orientAllPairing (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) : IsPairing (orientAll s).pi := by
  suffices fold : ∀ (vs : List (List (Fin d))) (M : Pairs d), IsPairing M → vs.Pairwise List.Disjoint →
      (∀ c ∈ vs, ∀ p ∈ c, ∃ q ∈ c, Edge M p q) → (∀ c ∈ vs, ∀ p ∈ c, ∃ q ∈ c, Edge s.W p q) →
      IsPairing (vs.foldl (fun m v => orientCycle m s.W v) M) by
    exact fold _ _ hp (distinctReports (hp.nodup_iff.mpr (List.nodup_finRange d)) nw)
      (fun _ h => (supportOfMem h).1.matched) (fun _ h => (supportOfMem h).1.probed)
  intro vs M pm dis hm hw; induction vs generalizing M with
  | nil => exact pm
  | cons c vs ih =>
    obtain ⟨notTouch,ds⟩ := List.pairwise_cons.mp dis
    apply ih _ (orientPairing pm nw (hm _ List.mem_cons_self) (hw _ List.mem_cons_self)) ds
    · intro v hv p h; obtain ⟨q,hq,e⟩ := hm v (List.mem_cons_of_mem _ hv) p h
      exact ⟨q,hq,retained e (fun bad => notTouch v hv bad h) (fun bad => notTouch v hv bad hq)⟩
    · exact fun v hv => hw _ (List.mem_cons_of_mem _ hv)

/-- Splicing two distinct stored pairs swaps their second endpoints, including
when one edge of the other color has the same endpoints. -/
theorem splicePairing {M : Pairs d} {a b} (pm : IsPairing M) (ha : a ∈ M) (hb : b ∈ M) (ne : a ≠ b) : IsPairing (splice M a b) := by
  have hb' : b ∈ M.erase a := List.mem_erase_of_ne (Ne.symm ne) |>.mpr hb
  let rest := (M.erase a).erase b
  have order : M.Perm (a::b::rest) := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  have swapped : (ends [(a.1,b.2),(b.1,a.2)]).Perm (ends [a,b]) := by
    change [a.1,b.2,b.1,a.2].Perm [a.1,a.2,b.1,b.2]; apply List.Perm.cons; exact List.reverse_perm [a.2,b.1,b.2]
  change (ends (splice M a b)).Perm _
  have perm : (ends (splice M a b)).Perm (ends M) := by
    apply List.Perm.trans _ (List.Perm.flatMap_right _ order.symm)
    change (ends (rest ++ [(a.1,b.2),(b.1,a.2)])).Perm (ends [a,b] ++ ends rest)
    rw [ends,List.flatMap_append]; exact List.perm_append_comm.trans (swapped.append_right _)
  exact perm.trans pm

end EulerianLE.CheckOrient

namespace EulerianLE.CheckMerge
open CheckProbe CheckCycles CheckOrient
variable {d : ℕ}

/-- A finite set closed under a perfect matching has even cardinality. The
matching need only be perfect *on the set*. -/
private theorem evenCard (M : Pairs d) (nd : (ends M).Nodup) (K : Finset (Fin d))
    (cover : ∀ p ∈ K, ∃ q ∈ K, Edge M p q) : Even K.card := by
  let pairs := M.filter fun a => decide (a.1 ∈ K ∧ a.2 ∈ K)
  have nd' : (ends pairs).Nodup := (show pairs.Sublist M from List.filter_sublist).flatMap _ |>.nodup nd
  have same : (ends pairs).toFinset = K := by
    ext p; simp only [List.mem_toFinset]; constructor
    · intro h; obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h; obtain ⟨_,both⟩ := List.mem_filter.mp ha
      simp only [decide_eq_true_eq] at both; simp at hp; rcases hp with rfl|rfl; exact both.1; exact both.2
    · intro hp; obtain ⟨q,hq,e|e⟩ := cover p hp <;> apply List.mem_flatMap.mpr <;> exact ⟨_,List.mem_filter.mpr ⟨e,by simp [hp,hq]⟩,by simp⟩
  have length (ps : Pairs d) : (ends ps).length = ps.length+ps.length := by
    induction ps with | nil => rfl | cons a ps ih => change (ends ps).length+2 = _; simp [ih]; omega
  rw [←same,List.toFinset_card_of_nodup nd',length]; exact ⟨_,rfl⟩

private theorem leftover {M : Pairs d} {a b : Fin d × Fin d} {p q} (e : Edge M p q)
    (a1 : p ≠ a.1) (a2 : p ≠ a.2) (b1 : p ≠ b.1) (b2 : p ≠ b.2) : Edge ((M.erase a).erase b) p q := by
  rcases e with h|h
  · left; apply (List.mem_erase_of_ne _).mpr; apply (List.mem_erase_of_ne _).mpr; exact h
    · intro eq; exact a1 (congrArg Prod.fst eq)
    · intro eq; exact b1 (congrArg Prod.fst eq)
  · right; apply (List.mem_erase_of_ne _).mpr; apply (List.mem_erase_of_ne _).mpr; exact h
    · intro eq; exact a2 (congrArg Prod.snd eq)
    · intro eq; exact b2 (congrArg Prod.snd eq)

/-- Removing one matching edge from each of two disjoint reported supports
doesn't disconnect either selected edge's endpoints. If it did, the W edges
would perfectly pair one component, but the old M edges would pair that same
component minus a single vertex. This includes a support of just two ports. -/
private theorem reconnect {M W : Pairs d} {vs : List (Fin d)} (s : Support M W vs)
    (nm : (ends M).Nodup) (nw : (ends W).Nodup) (a b : Fin d × Fin d) (ha : a ∈ M)
    (a1 : a.1 ∈ vs) (a2 : a.2 ∈ vs) (b1 : b.1 ∉ vs) (b2 : b.2 ∉ vs) :
    Connected ((M.erase a).erase b) W a.1 a.2 := by
  classical
  let R := (M.erase a).erase b
  let K := vs.toFinset.filter fun p => Connected R W a.1 p
  have mem (p) : p ∈ K ↔ p ∈ vs ∧ Connected R W a.1 p := by simp [K]
  have self : a.1 ∈ K := (mem _).mpr ⟨a1,.refl _⟩
  by_contra no
  have away : a.2 ∉ K := fun h => no ((mem _).mp h).2
  have even := evenCard W nw K fun p hp => by
    obtain ⟨vp,conn⟩ := (mem _).mp hp; obtain ⟨q,vq,e⟩ := s.probed p vp
    exact ⟨q,(mem _).mpr ⟨vq,conn.trans (.arc e)⟩,e⟩
  have odd := evenCard M nm (K.erase a.1) fun p hp => by
    obtain ⟨p1,pk⟩ := Finset.mem_erase.mp hp; obtain ⟨vp,conn⟩ := (mem _).mp pk
    have p2 : p ≠ a.2 := by rintro rfl; exact away pk
    obtain ⟨q,vq,e⟩ := s.matched p vp
    have er : Edge R p q := leftover e p1 p2 (by rintro rfl; exact b1 vp) (by rintro rfl; exact b2 vp)
    have q1 : q ≠ a.1 := by
      intro h; subst q; have old : Edge M a.1 a.2 := Or.inl (by simpa using ha)
      exact p2 (Option.some.inj ((lookup nm (Or.symm e)).symm.trans (lookup nm old)))
    exact ⟨q,Finset.mem_erase.mpr ⟨q1,(mem _).mpr ⟨vq,conn.trans (.matchEdge er)⟩⟩,e⟩
  obtain ⟨u,hu⟩ := even; obtain ⟨v,hv⟩ := odd; have := Finset.card_erase_add_one self; omega

private theorem liftConnected {M N W : Pairs d} (edges : ∀ a ∈ M, Connected N W a.1 a.2) {p q} (con : Connected M W p q) : Connected N W p q := by
  induction con with
  | refl => exact .refl _
  | arc e => exact .arc e
  | matchEdge e => rcases e with e|e; exact edges _ e; exact (edges _ e).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

private theorem choose {M W : Pairs d} {vs} (nd : (ends M).Nodup) (mem : vs ∈ gammaCycles M W) : ∃ a ∈ M,
    firstPairWith M (fun p => decide (p ∈ vs)) = some a ∧ a.1 ∈ vs ∧ a.2 ∈ vs := by
  obtain ⟨s,p,hp⟩ := supportOfMem mem; obtain ⟨q,hq,e⟩ := s.matched p hp
  have ex : ∃ a ∈ M, a.1 ∈ vs := by rcases e with e|e; exact ⟨_,e,hp⟩; exact ⟨_,e,hq⟩
  obtain ⟨w,hw,hv⟩ := ex
  let pred := fun i => decide (i ∈ vs) && M.any (fun a => decide (a.1 = i))
  cases h : (List.finRange d).find? pred with
  | none => have bad := List.find?_eq_none.mp h w.1 (List.mem_finRange _); have any : M.any (fun a => decide (a.1 = w.1)) := List.any_eq_true.mpr ⟨w,hw,by simp⟩; simp [pred,hv,any] at bad
  | some i =>
    have both := List.find?_some h; simp only [pred,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at both
    cases ha : M.find? (fun a => decide (a.1 = i)) with
    | none => obtain ⟨a,mem',eq⟩ := both.2; have := List.find?_eq_none.mp ha a mem'; simp [eq] at this
    | some a => have ma := List.mem_of_find?_eq_some ha; have eq : a.1 = i := by simpa using List.find?_some ha
                have av : a.1 ∈ vs := eq ▸ both.1
                refine ⟨a,ma,?_,av,?_⟩
                · unfold firstPairWith; change ((List.finRange d).find? pred).bind _ = _; simp [h,ha]
                · obtain ⟨r,hr,er⟩ := s.matched a.1 av; have ea : Edge M a.1 a.2 := Or.inl (by simpa using ma)
                  exact (Option.some.inj ((lookup nd er).symm.trans (lookup nd ea))) ▸ hr

private noncomputable def disconnected (M W : Pairs d) : Finset (Fin d × Fin d) := by
  classical exact Finset.univ.filter fun (p,q) => ¬ Connected M W p q

noncomputable def rank (s : Store d) := (disconnected s.pi s.W).card

private theorem spliceProgress {M W : Pairs d} {A B : List (Fin d)} (sa : Support M W A) (sb : Support M W B) (dis : A.Disjoint B)
    (nd : (ends M).Nodup) (nw : (ends W).Nodup) (a b : Fin d × Fin d) (ha : a ∈ M) (hb : b ∈ M)
    (a1 : a.1 ∈ A) (a2 : a.2 ∈ A) (b1 : b.1 ∈ B) (b2 : b.2 ∈ B) :
    (disconnected (splice M a b) W).card < (disconnected M W).card := by
  classical
  let R := (M.erase a).erase b; let N := splice M a b
  have extend {p q} (c : Connected R W p q) : Connected N W p q := by
    apply liftConnected _ c; intro e he; apply Connected.matchEdge; left; exact List.mem_append_left _ he
  have pathA := extend (reconnect sa nd nw a b ha a1 a2 (fun h => dis h b1) (fun h => dis h b2))
  have pathB := reconnect sb nd nw b a hb b1 b2 (dis a1) (dis a2)
  have eb : Connected N W b.1 b.2 := extend (by simpa [R,List.erase_comm] using pathB)
  have liftOld {p q} (c : Connected M W p q) : Connected N W p q := by
    apply liftConnected _ c; intro e he
    by_cases h : e=a
    · subst e; exact pathA
    by_cases j : e=b
    · subst e; exact eb
    apply extend; apply Connected.matchEdge; left
    exact (List.mem_erase_of_ne j).mpr ((List.mem_erase_of_ne h).mpr (by simpa using he))
  have newEdge : Connected N W a.1 b.2 := .matchEdge (Or.inl (by simp [N,splice]))
  have oldNo : ¬ Connected M W a.1 b.2 := fun c => dis ((closed nd nw sa c).mp a1) b2
  apply Finset.card_lt_card
  have sub : disconnected N W ⊆ disconnected M W := by
    intro v; simp only [disconnected,Finset.mem_filter,Finset.mem_univ,true_and]; exact fun h c => h (liftOld c)
  apply (Finset.ssubset_iff_of_subset sub).mpr; exact ⟨(a.1,b.2),by simp [disconnected,oldNo],by simp [disconnected,newEdge]⟩

/-- Each actual pass through Program 4’s merge loop strictly decreases the
number of disconnected ordered pairs. This does not require a completeness
claim for the executable cycle enumeration. -/
theorem mergeProgress (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) (two : twoCycles s = true) :
    rank (mergeStep s) < rank s ∧ IsPairing (mergeStep s).pi ∧ (mergeStep s).W = s.W := by
  have nd := hp.nodup_iff.mpr (List.nodup_finRange _)
  cases h : gammaCycles s.pi s.W with
  | nil => simp [twoCycles,h] at two
  | cons A rest => cases rest with
    | nil => simp [twoCycles,h] at two
    | cons B more =>
      have ma : A ∈ gammaCycles s.pi s.W := by simp [h]
      have mb : B ∈ gammaCycles s.pi s.W := by simp [h]
      obtain ⟨a,ha,pa,a1,a2⟩ := choose nd ma; obtain ⟨b,hb,pb,b1,b2⟩ := choose nd mb
      have dis := distinctReports nd nw; rw [h] at dis
      have ab := (List.pairwise_cons.mp dis).1 B List.mem_cons_self
      have ne : a ≠ b := by rintro rfl; exact ab a1 b1
      simp only [mergeStep,h,pa,pb]; exact ⟨spliceProgress (supportOfMem ma).1 (supportOfMem mb).1 ab nd nw a b ha hb a1 a2 b1 b2,splicePairing hp ha hb ne,trivial⟩

private theorem changesOnlyPi (s : Store d) : mergeStep s = {s with pi := (mergeStep s).pi} := by
  unfold mergeStep; cases h : gammaCycles s.pi s.W with
  | nil => rfl
  | cons a tl => cases tl with
    | nil => rfl
    | cons b rest => dsimp only; cases firstPairWith s.pi (fun p => decide (p ∈ a)) <;> cases firstPairWith s.pi (fun p => decide (p ∈ b)) <;> rfl

inductive MergesTo : Store d → Store d → Prop where
  | done {s} : twoCycles s = false → MergesTo s s
  | pass {s t} : twoCycles s = true → MergesTo (mergeStep s) t → MergesTo s t

theorem exits (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) :
    ∃ t, MergesTo s t ∧ twoCycles t = false ∧ IsPairing t.pi ∧ t = {s with pi := t.pi} := by
  cases h : twoCycles s with
  | false => exact ⟨s,.done h,h,hp,rfl⟩
  | true =>
    obtain ⟨lt,pair,keep⟩ := mergeProgress s hp nw h
    obtain ⟨t,path,stop,ok,store⟩ := exits (mergeStep s) pair (by rwa [keep])
    refine ⟨t,.pass h path,stop,ok,?_⟩
    calc t = {mergeStep s with pi := t.pi} := store
         _ = {s with pi := t.pi} := congrArg (fun w : Store d => {w with pi := t.pi}) (changesOnlyPi s)
termination_by rank s

/-- Realization of the silent loop in the standalone interpreter. No sends,
observations, consumptions, or deliveries occur along this path. -/
theorem execute {O : Type} {s t : Store d} (path : MergesTo s t) {code k : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O}
    {σ ρ rest} {c : LConfig (code.prog s₀ out)}
    (hs : c.status = .running ⟨⟨s,σ,ρ⟩,.code (.loop (fun ctx => twoCycles ctx.store) (.set mergeStep .done) k)::rest,none⟩) :
    Relation.ReflTransGen (fun a b : LConfig (code.prog s₀ out) => a.opStep = some b) c
      {c with status := .running ⟨⟨t,σ,ρ⟩,.code k::rest,none⟩} := by
  let loop : Code d (Store d) := .loop (fun ctx => twoCycles ctx.store) (.set mergeStep .done) k
  induction path generalizing c with
  | done stop => apply Relation.ReflTransGen.single; simp [LConfig.opStep,hs,Code.prog,RunState.step,bstep,stop]
  | @pass s t go _ ih =>
    let a : LConfig (code.prog s₀ out) := {c with status := .running ⟨⟨s,σ,ρ⟩,.code (.set mergeStep .done):: .code loop :: rest,none⟩}
    let b : LConfig (code.prog s₀ out) := {c with status := .running ⟨⟨mergeStep s,σ,ρ⟩,.code .done:: .code loop :: rest,none⟩}
    let e : LConfig (code.prog s₀ out) := {c with status := .running ⟨⟨mergeStep s,σ,ρ⟩,.code loop :: rest,none⟩}
    have one : c.opStep = some a := by simp [LConfig.opStep,hs,Code.prog,RunState.step,bstep,go,a,loop]
    apply Relation.ReflTransGen.head (b := a) one
    apply Relation.ReflTransGen.head (b := b) (by rfl)
    apply Relation.ReflTransGen.head (b := e) (by rfl)
    exact ih (c := e) rfl

end EulerianLE.CheckMerge

namespace EulerianLE.BranchProgress
open ChunkParallel
abbrev Stack (d : ℕ) (S : Type) := List (Frame d S)
variable {d : ℕ} {S : Type}

/-- A bound on branch operations, independent of intervening shared-context
writes. Each wait can be enabled by one pulse at one of its ports. -/
def Bounded : ℕ → Stack d S → Prop
  | 0, st => ∀ ctx, bstep ctx st = .finished
  | n+1, st => ∀ ctx, match bstep ctx st with
    | .finished => True
    | .halt => False
    | .send _ _ s | .tau _ s => Bounded n s
    | .block g f => g.need ≤ 1 ∧ g.ports.Nonempty ∧ ∀ p ∈ g.ports, Bounded n (f p).2

private theorem extend {st : Stack d S} {n} (h : Bounded n st) : Bounded (n+1) st := by
  induction n generalizing st with
  | zero => intro ctx; rw [h ctx]; trivial
  | succ n ih =>
    intro ctx; specialize h ctx; cases he : bstep ctx st <;> rw [he] at h
    all_goals first | trivial | contradiction | exact ih h | exact ⟨h.1,h.2.1,fun p hp => ih (h.2.2 p hp)⟩
private theorem mono {st : Stack d S} {n m} (h : Bounded n st) (le : n ≤ m) : Bounded m st := by
  induction m,le using Nat.le_induction with | base => exact h | succ _ _ ih => exact extend ih

def depth : ORLine d → ℕ
  | .ret _ => 1
  | .i8 | .i13 | .f2s _ _ | .p12s => 2
  | .i7 | .i12 | .f2 _ | .p12 => 3
  | .i6 | .i11 | .f1s _ _ | .p11s => 4
  | .i4 | .f1 _ | .p11 => 5
  | .i3 | .p3 _ => 6

theorem orBound (i j : Fin d) (k : OrOut → Code d S) (rest : Stack d S) (n : ℕ)
    (endB : ∀ o, Bounded n (.code (k o)::rest)) (l : ORLine d) :
    Bounded (n + depth l) (.orf ⟨i,j,l⟩ k :: rest) := by
  have down (m : ORLine d) (h : depth m < depth l) := orBound i j k rest n endB m
  cases l with
  | ret o => intro ctx; exact endB o
  | i3 | i7 | i12 | f1s | f2s | p11s | p12s => intro ctx; dsimp [bstep,orStep,BStep.sendAt]; apply mono (down _ ?_) <;> simp [depth]
  | i4 | i6 | i8 | i11 | i13 | p3 | f1 | f2 | p11 | p12 =>
    intro ctx; dsimp [bstep,orStep,BStep.takeAt]; refine ⟨by decide,by simp,?_⟩
    intro q hq; try split_ifs
    all_goals apply mono (down _ ?_) <;> simp [depth]
termination_by depth l

private theorem call (a : Fin d × Fin d) (i j : Fin d) (bit : Bool) :
    Bounded 9 [.code (.orCall (.participant bit) i j fun o => .set (setOut a o) .done)] := by
  intro ctx
  apply orBound i j _ _ 2 _ (.p3 bit)
  intro o ctx ctx' ctx''; rfl

private theorem forward (i j : Fin d) {k : Code d S} {n} (h : Bounded n [.code k]) :
    Bounded (n+2) [.code (.consumeAt {i,j} fun s => .send (if s = i then j else i) k)] := by
  intro ctx; refine ⟨le_rfl,by simp,?_⟩; intro q _ ctx'; exact h

theorem relayBound (a : Fin d × Fin d) : Bounded 17 [.code (relayBranch a)] := by
  obtain ⟨i,j⟩ := a; unfold relayBranch; apply forward; apply forward
  intro ctx; dsimp [bstep]; split
  · apply mono (n := 10) _ (by decide); intro ctx'; exact call _ _ _ _
  · intro ctx' w; refine ⟨le_rfl,by simp,?_⟩; intro q _ ctx''; exact call _ _ _ _

inductive Capacity : List (Stack d S) → ℕ → Prop where
  | nil : Capacity [] 0
  | cons {s ss n m} : Bounded n s → Capacity ss m → Capacity (s::ss) (n+m)

theorem initial (as : Pairs d) : Capacity ((as.map relayBranch).map fun c => [.code c]) (17*as.length) := by
  induction as with | nil => exact .nil | cons a as ih => simpa [Nat.mul_add,Nat.add_comm] using Capacity.cons (relayBound a) ih

private theorem changeOne {bs : List (Stack d S)} {N j s s'} (cap : Capacity bs N) (hs : bs[j]? = some s)
    (change : ∀ n, Bounded n s → ∃ m < n, Bounded m s') : ∃ N' < N, Capacity (bs.set j s') N' := by
  induction cap generalizing j with
  | nil => simp at hs
  | @cons st tail n m head cap ih =>
    cases j with
    | zero => simp at hs; subst s; obtain ⟨n',lt,bd⟩ := change _ head; exact ⟨n'+m,by omega,.cons bd cap⟩
    | succ j => obtain ⟨m',lt,cap'⟩ := ih hs; exact ⟨n+m',by omega,.cons head cap'⟩

private theorem boundedAt {bs : List (Stack d S)} {N j : ℕ} {s} (cap : Capacity bs N) (hs : bs[j]? = some s) : ∃ n, Bounded n s := by
  induction cap generalizing j with
  | nil => simp at hs
  | cons head _ ih => cases j with
    | zero => simp at hs; subst s; exact ⟨_,head⟩
    | succ j => exact ih hs

theorem tauLess {ctx : Ctx d S} {bs N j c s} (cap : Capacity bs N) (hp : Pick ctx bs j (.tau c s)) :
    ∃ M < N, Capacity (bs.set j s) M := by
  obtain ⟨st,sel,h⟩ := hp; apply changeOne cap sel; intro n bd
  cases n with
  | zero => have eq := bd ctx; rw [h] at eq; contradiction
  | succ n => refine ⟨n,Nat.lt_succ_self _,?_⟩; have v := bd ctx; rwa [h] at v

theorem sendLess {ctx : Ctx d S} {bs N j i c s} (cap : Capacity bs N) (hp : Pick ctx bs j (.send i c s)) :
    ∃ M < N, Capacity (bs.set j s) M := by
  obtain ⟨st,sel,h⟩ := hp; apply changeOne cap sel; intro n bd
  cases n with
  | zero => have eq := bd ctx; rw [h] at eq; contradiction
  | succ n => refine ⟨n,Nat.lt_succ_self _,?_⟩; have v := bd ctx; rwa [h] at v

theorem testLess {ctx : Ctx d S} {bs N j g f p} (cap : Capacity bs N) (hp : Pick ctx bs j (.block g f)) (mem : p ∈ g.ports) :
    ∃ M < N, Capacity (bs.set j (f p).2) M := by
  obtain ⟨st,sel,h⟩ := hp; apply changeOne cap sel; intro n bd
  cases n with
  | zero => have eq := bd ctx; rw [h] at eq; contradiction
  | succ n => refine ⟨n,Nat.lt_succ_self _,?_⟩; have v := bd ctx; rw [h] at v; exact v.2.2 p mem

theorem guardInfo {ctx : Ctx d S} {bs N j g f} (cap : Capacity bs N) (hp : Pick ctx bs j (.block g f)) :
    g.need ≤ 1 ∧ g.ports.Nonempty := by
  obtain ⟨st,sel,h⟩ := hp; obtain ⟨n,bd⟩ := boundedAt cap sel
  cases n with
  | zero => have eq := bd ctx; rw [h] at eq; contradiction
  | succ n => have v := bd ctx; rw [h] at v; exact ⟨v.1,v.2.1⟩

private theorem finishedEmpty (ctx : Ctx d S) (st : Stack d S) (h : bstep ctx st = .finished) : st = [] := by
  cases st with
  | nil => rfl
  | cons fr tl => cases fr with
    | orf o k => cases o with | mk i j line => cases line <;> simp [bstep,orStep,BStep.takeAt,BStep.sendAt] at h
    | code c => cases c <;> simp [bstep,BStep.sendAt] at h <;> split at h <;> contradiction

theorem waiting {O : Type} (ctx : Ctx d S) (main : Stack d S) (bs : List (Stack d S)) (out : Ctx d S → O)
    {gs fl sc} (ins : RunState.step out ⟨ctx,main,some bs⟩ = .test gs fl sc) : ∃ g ∈ gs, ∃ j f, Pick ctx bs j (.block g f) := by
  have notEmpty : ¬ ∀ s ∈ bs, s = [] := by
    intro all; unfold RunState.step at ins
    cases h : firstActive (withIdx (bs.map (bstep ctx)) 0) with
    | none => simp [h] at ins; rw [if_pos all] at ins; contradiction
    | some v => obtain ⟨j,b⟩ := v; cases b <;> simp [h] at ins
  push Not at notEmpty; obtain ⟨s,hs,nonempty⟩ := notEmpty
  obtain ⟨j,hjlt,hj⟩ := List.mem_iff_getElem.mp hs
  have pick : Pick ctx bs j (bstep ctx s) := ⟨s,by simp [List.getElem?_eq_getElem hjlt,hj],rfl⟩
  obtain ⟨g,f,eq,hg⟩ := testCovers ins pick (fun h => nonempty (finishedEmpty ctx s h))
  exact ⟨g,hg,j,f,eq ▸ pick⟩

variable {O : Type} (code : Code d S) (s₀ : S) (out : Ctx d S → O)
private abbrev PC := LConfig (code.prog s₀ out)
variable {code s₀ out}

theorem advance {c z : PC code s₀ out} {ctx main bs N} (cap : Capacity bs N)
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (op : c.opStep = some z) :
    z.status = .running ⟨ctx,main,none⟩ ∨ ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Capacity bs' M := by
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at op; generalize hi : (code.prog s₀ out).step st = instr at ins op
  cases ins with
  | join => cases Option.some.inj op; exact Or.inl rfl
  | halt _ pick =>
    obtain ⟨s,sel,h⟩ := pick; obtain ⟨n,bd⟩ := boundedAt cap sel
    cases n with | zero => have eq := bd ctx; rw [h] at eq; contradiction | succ n => have eq := bd ctx; rw [h] at eq; exact False.elim eq
  | tau _ _ _ pick => obtain ⟨m,lt,ok⟩ := tauLess cap pick; cases Option.some.inj op; exact Or.inr ⟨m,lt,_,_,rfl,ok⟩
  | send _ _ _ _ pick => obtain ⟨m,lt,ok⟩ := sendLess cap pick; cases Option.some.inj op; exact Or.inr ⟨m,lt,_,_,rfl,ok⟩
  | test gs sc _ success =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some v => obtain ⟨n,g,p⟩ := v; obtain ⟨mem,_,_,pick,hsc⟩ := success _ _ _ _ hf
                obtain ⟨m,lt,ok⟩ := testLess cap pick mem
                cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;> exact Or.inr ⟨m,lt,_,_,rfl,ok⟩

private theorem feedOnce {c : PC code s₀ out} {ctx main bs N} (cap : Capacity bs N)
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (off : c.opStep = none) : ∃ a z,
    LStep _ c a ∧ a.status = c.status ∧ a.opStep = some z := by
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at off; generalize hi : (code.prog s₀ out).step st = instr at ins off
  cases ins with
  | join | tau | send | halt => contradiction
  | test gs sc _ _ =>
    obtain ⟨g,mem,j,f,pick⟩ := waiting ctx main bs out hi
    obtain ⟨need,p,hp⟩ := guardInfo cap pick
    have miss : fireFrom c.queue gs 0 = none := by
      cases h : fireFrom c.queue gs 0 with
      | none => rfl
      | some v => obtain ⟨n,g',p'⟩ := v; cases ht : g'.take <;> simp [h,ht] at off
    have quiet : c.enabled = false := by simp [LConfig.enabled,hs,hi,miss]; rfl
    let a : PC code s₀ out := {c with queue := Function.update c.queue p (c.queue p + 1)}
    suffices h : ∃ z, a.opStep = some z by obtain ⟨z,hz⟩ := h; exact ⟨a,z,LStep.deliver _ p quiet,rfl,hz⟩
    have h := readyGuard g mem a.queue p hp (by dsimp [a]; simp only [Function.update_self]; omega) 0
    change c.status = .running st at hs; have ha : a.status = .running st := hs
    simp only [LConfig.opStep,ha,hi]; cases hf : fireFrom a.queue gs 0 with
    | none => contradiction
    | some v => obtain ⟨n,g',p'⟩ := v; cases ht : g'.take <;> simp [hf,ht]

/-- From any bounded collection of parallel branches a legal continuation
reaches the join. Deliver at most one pulse between two operations, and only
when the node is disabled. This asserts existence, not scheduler fairness. -/
theorem canJoin {c : PC code s₀ out} {ctx main bs N} (cap : Capacity bs N)
    (hs : c.status = .running ⟨ctx,main,some bs⟩) : ∃ a ctx',
    Relation.ReflTransGen (LStep _) c a ∧ a.status = .running ⟨ctx',main,none⟩ := by
  obtain ⟨a,z,path,hst,op⟩ : ∃ a z, Relation.ReflTransGen (LStep _) c a ∧ a.status = c.status ∧ a.opStep = some z := by
    cases h : c.opStep with
    | some z => exact ⟨c,z,.refl,rfl,h⟩
    | none => obtain ⟨a,z,st,hst,op⟩ := feedOnce cap hs h; exact ⟨a,z,.single st,hst,op⟩
  have toZ := path.tail (LStep.op _ _ op)
  rcases advance cap (hst.trans hs) op with done|⟨m,lt,ctx',bs',running,cap'⟩
  · exact ⟨z,ctx,toZ,done⟩
  · obtain ⟨final,w,rest,endSt⟩ := canJoin cap' running
    exact ⟨final,w,toZ.trans rest,endSt⟩
termination_by N

end EulerianLE.BranchProgress

namespace EulerianLE.ObservationDrain
variable {d : ℕ} {O : Type} {P : NodeProg d O}

def Payable (c : LConfig P) (i : Fin d) (n : ℕ) := ∃ z,
  Relation.ReflTransGen (fun a b : LConfig P => a.opStep = some b) c z ∧ n ≤ z.consumed i

private theorem consumedMono {c z : LConfig P} (op : c.opStep = some z) (i : Fin d) : c.consumed i ≤ z.consumed i := by
  unfold LConfig.opStep at op; repeat' split at op
  all_goals first | contradiction | (cases op; exact le_rfl) | (cases op; dsimp only; simp [Function.update]; split <;> simp_all)

private theorem disabled {c : LConfig P} (off : c.enabled = false) : c.opStep = none := by
  unfold LConfig.enabled at off; unfold LConfig.opStep; repeat' split at *
  all_goals simp_all

private theorem already {c : LConfig P} {i n} (h : Payable c i n) (off : c.opStep = none) : n ≤ c.consumed i := by
  obtain ⟨z,path,hn⟩ := h; rcases path.cases_head with rfl|⟨_,op,_⟩; exact hn; rw [off] at op; contradiction

private theorem persists {c z : LConfig P} {i n} (h : Payable c i n) (op : c.opStep = some z) : Payable z i n := by
  obtain ⟨y,path,hn⟩ := h; rcases path.cases_head with rfl|⟨w,op',tail⟩
  · exact ⟨_,.refl,hn.trans (consumedMono op i)⟩
  · rw [op] at op'; cases op'; exact ⟨y,tail,hn⟩

/-- It suffices to discharge a debt at the instruction that first creates it.
A deterministic operation cannot invalidate a previous operations-only witness;
a legal external event can occur only once any previous debt is paid. -/
theorem ofNew (check : ∀ (c z : LConfig P), LReach P c → c.opStep = some z → ∀ i,
    c.obs i < z.obs i → Payable z i (z.obs i)) : LocalCond3 P := by
  intro c hr i; change Payable c i (c.obs i); induction hr with
  | refl => exact ⟨_,.refl,le_rfl⟩
  | @tail c z path st ih => cases st with
    | wake hs => have paid := already ih (by simp [LConfig.opStep,hs]); exact ⟨_,.refl,paid⟩
    | deliver j off => have paid := already ih (disabled off); exact ⟨_,.refl,paid⟩
    | op y op =>
      by_cases h : c.obs i < z.obs i
      · exact check _ z path op i h
      · obtain ⟨y,walk,paid⟩ := persists ih op; exact ⟨y,walk,by omega⟩

private theorem findShrink {α : Type} {a b : α → Bool} {p : α} (xs : List α)
    (ha : xs.find? a = some p) (smaller : ∀ x, b x = true → a x = true) (keep : b p = true) : xs.find? b = some p := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    cases hx : a x with
    | false => have no : b x = false := by cases hb : b x <;> simp_all
               simpa [List.find?,no] using ih (by simpa [List.find?,hx] using ha)
    | true => simp [List.find?,hx] at ha; subst x; simp [List.find?,keep]

theorem selectShrink {g : Guard d} {q r : Fin d → ℕ} {p} (selected : g.select q = some p)
    (shrink : ∀ i, r i ≤ q i) (keep : r p = q p) : g.select r = some p := by
  apply findShrink _ selected
  · intro x h; simp at h ⊢; exact ⟨h.1,h.2.1.trans (shrink x),h.2.2.trans (shrink x)⟩
  · have h := List.find?_some selected; simpa [keep] using h

variable {S : Type}
open BranchProgress ChunkParallel

/-- This branch has committed to the observed pulse. Other branches may
shrink any queues except the observed one before the branch runs again. -/
def Claim (Q : Fin d → ℕ) (p : Fin d) : ℕ → Stack d S → Prop
  | 0, _ => False
  | n+1, s => ∀ (ctx : Ctx d S) (r : Fin d → ℕ), (∀ i, r i ≤ Q i) → r p = Q p →
    match bstep ctx s with
    | .tau _ st => Claim r p n st
    | .block g f => g.select r = some p ∧ (g.take = true ∨ Claim r p n (f p).2)
    | _ => False

private theorem weaken {Q r : Fin d → ℕ} {p n} {s : Stack d S} (cl : Claim Q p n s)
    (le : ∀ i, r i ≤ Q i) (eq : r p = Q p) : Claim r p n s := by
  cases n with | zero => exact cl | succ n => exact fun ctx t h e => cl ctx t (fun i => (h i).trans (le i)) (e.trans eq)

def Pending (bs : List (Stack d S)) (Q : Fin d → ℕ) (p : Fin d) := ∃ j : ℕ, ∃ s n, bs[j]? = some s ∧ Claim Q p n s

private theorem updatePending {bs : List (Stack d S)} {Q r : Fin d → ℕ} {p j s t} (pend : Pending bs Q p) (sel : bs[j]? = some s)
    (le : ∀ i, r i ≤ Q i) (eq : r p = Q p) (same : ∀ n, Claim Q p n s → ∃ m, Claim r p m t) : Pending (bs.set j t) r p := by
  obtain ⟨k,u,n,hk,cl⟩ := pend; by_cases he : k=j
  · subst k; rw [sel] at hk; cases hk; obtain ⟨m,ok⟩ := same n cl
    exact ⟨j,t,m,by simp [List.getElem?_set, List.getElem?_eq_some_iff.mp sel |>.choose],ok⟩
  · exact ⟨k,u,n,by simpa [List.getElem?_set,he,Ne.symm he] using hk,weaken cl le eq⟩

theorem selected {Q : Fin d → ℕ} {gs : List (Guard d)} {k n g p} (hf : fireFrom Q gs k = some (n,g,p)) : g.select Q = some p := by
  induction gs generalizing k with
  | nil => contradiction
  | cons a gs ih => cases h : a.select Q with
    | none => exact ih (by simpa [fireFrom,h] using hf)
    | some x => simp [fireFrom,h] at hf; obtain ⟨rfl,rfl,rfl⟩ := hf; exact h

private theorem notFinished {s : Stack d S} {Q p n} (cl : Claim Q p n s) (ctx : Ctx d S) : bstep ctx s ≠ .finished := by
  intro e; cases n with | zero => exact cl | succ n => have v := cl ctx Q (fun _ => le_rfl) rfl; rw [e] at v; exact v

private theorem stepExists {code : Code d S} {s₀ : S} {out : Ctx d S → O} {c : LConfig (code.prog s₀ out)} {ctx main bs p}
    (pend : Pending bs c.queue p) (hs : c.status = .running ⟨ctx,main,some bs⟩) : ∃ z, c.opStep = some z := by
  obtain ⟨j,s,n,sel,cl⟩ := pend
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩; change c.status = .running st at hs
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  simp only [LConfig.opStep,hs]; generalize hi : (code.prog s₀ out).step st = instr at ins ⊢
  cases ins with
  | join | halt | tau | send => exact ⟨_,rfl⟩
  | test gs sc _ _ =>
    obtain ⟨g,f,e,hg⟩ := testCovers hi (show Pick ctx bs j (bstep ctx s) from ⟨s,sel,rfl⟩) (notFinished cl ctx)
    cases n with
    | zero => exact False.elim cl
    | succ n =>
      have v := cl ctx c.queue (fun _ => le_rfl) rfl; rw [e] at v
      have ok := List.find?_some v.1; simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      have fire := readyGuard g hg c.queue p ok.1 ok.2 0
      cases hf : fireFrom c.queue gs 0 with
      | none => contradiction
      | some triple => obtain ⟨_,g',q⟩ := triple; cases ht : g'.take <;> simp [hf,ht]

variable {N : ℕ}

private theorem pendingStep {code : Code d S} {s₀ : S} {out : Ctx d S → O} {c z : LConfig (code.prog s₀ out)} {ctx main bs p}
    (cap : Capacity bs N) (pend : Pending bs c.queue p) (hs : c.status = .running ⟨ctx,main,some bs⟩) (op : c.opStep = some z) :
    c.consumed p < z.consumed p ∨ ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Capacity bs' M ∧ Pending bs' z.queue p := by
  have adv := BranchProgress.advance cap hs op
  have lift {w b} (h : z.status = .running ⟨w,main,some b⟩) (pending : Pending b z.queue p) :
      ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Capacity bs' M ∧ Pending bs' z.queue p := by
    rcases adv with join|⟨m,lt,u,v,e,cm⟩
    · rw [h] at join; cases join
    · rw [h] at e; cases e; exact ⟨m,lt,_,_,h,cm,pending⟩
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩; change c.status = .running st at hs
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at op; generalize hi : (code.prog s₀ out).step st = instr at ins op
  cases ins with
  | join empty => obtain ⟨j,s,n,hj,cl⟩ := pend; have he := empty s (List.mem_of_getElem? hj); subst s; exact (notFinished cl ctx rfl).elim
  | halt _ _ => cases Option.some.inj op; rcases adv with h|⟨_,_,_,_,h,_⟩ <;> cases h
  | tau j w t pick =>
    cases Option.some.inj op; apply Or.inr; apply lift rfl; obtain ⟨s,sel,h⟩ := pick
    apply updatePending pend sel (fun _ => le_rfl) rfl; intro n cl
    cases n with | zero => exact False.elim cl | succ n => have v := cl ctx _ (fun _ => le_rfl) rfl; rw [h] at v; exact ⟨_,v⟩
  | send j i w t pick =>
    cases Option.some.inj op; apply Or.inr; apply lift rfl; obtain ⟨s,sel,h⟩ := pick
    apply updatePending pend sel (fun _ => le_rfl) rfl; intro n cl
    cases n with | zero => exact False.elim cl | succ n => have v := cl ctx _ (fun _ => le_rfl) rfl; rw [h] at v; exact False.elim v
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨n,g,q⟩ := triple; obtain ⟨_,j,f,⟨s,sel,h⟩,succSt⟩ := win _ _ _ _ hf
      have chose := selected hf
      cases ht : g.take with
      | false =>
        simp [hf,ht,succSt] at op; subst z; apply Or.inr; apply lift rfl
        apply updatePending pend sel (fun _ => le_rfl) rfl; intro n cl
        cases n with
        | zero => exact False.elim cl
        | succ n => have v := cl ctx _ (fun _ => le_rfl) rfl; rw [h] at v; have eq := chose.symm.trans v.1; cases eq; exact ⟨_,v.2.resolve_left (by simp [ht])⟩
      | true =>
        simp [hf,ht,succSt] at op; subst z; by_cases eq : p=q
        · subst q; left; simp
        · apply Or.inr; apply lift rfl; apply updatePending pend sel
          · intro i; dsimp only; by_cases he : i=q <;> simp [Function.update,he]
          · simp [Function.update,eq]
          · intro n cl; cases n with
            | zero => exact False.elim cl
            | succ n => have v := cl ctx _ (fun _ => le_rfl) rfl; rw [h] at v; exact (eq (Option.some.inj (v.1.symm.trans chose))).elim

/-- A committed branch pays its observer before any new delivery is needed.
Other branches may win tests and take steps first; the whole parallel rank,
not just the committed branch's rank, strictly decreases. -/
theorem payPending {N : ℕ} {code : Code d S} {s₀ : S} {out : Ctx d S → O} {c : LConfig (code.prog s₀ out)} {ctx main bs p}
    (cap : Capacity bs N) (pend : Pending bs c.queue p) (hs : c.status = .running ⟨ctx,main,some bs⟩) : Payable c p (c.consumed p+1) := by
  obtain ⟨z,op⟩ := stepExists pend hs
  rcases pendingStep cap pend hs op with paid|⟨m,lt,w,b,h,cm,pending⟩
  · exact ⟨z,.single op,paid⟩
  · obtain ⟨y,tail,done⟩ := payPending cm pending h
    have := consumedMono op p; exact ⟨y,tail.head op,by omega⟩
termination_by N

end EulerianLE.ObservationDrain

namespace EulerianLE.CheckReceive
open ObservationDrain
variable {d : ℕ} {S O : Type} {code : Code d S} {s₀ : S} {out : Ctx d S → O}
private abbrev LC (code : Code d S) (s₀ : S) (out : Ctx d S → O) := LConfig (code.prog s₀ out)
private abbrev Walk {P : NodeProg d O} := Relation.ReflTransGen (fun a b : LConfig P => a.opStep = some b)

theorem selectSelf (i : Fin d) (need : ℕ) (take : Bool) (Q : Fin d → ℕ) (pos : max need 1 ≤ Q i) :
    (Guard.mk need {i} take).select Q = some i := by
  unfold Guard.select
  cases h : (List.finRange d).find? (fun q => decide (q ∈ ({i} : Finset _)) && decide (max need 1 ≤ Q q)) with
  | none => have no := List.find?_eq_none.mp h i (List.mem_finRange i); simp [pos] at no
  | some q => have ok := List.find?_some h; simp at ok; rw [ok.1]

/-- The actual path of `takeN` in the main interpreter, with no deliveries or
assumptions on the other queues. Exposes both protocol and VM counters. -/
theorem takeRun (p : Fin d) (n : ℕ) {k : Code d S} {rest ctx} {c : LC code s₀ out}
    (hs : c.status = .running ⟨ctx,.code (takeN p n k)::rest,none⟩) (ready : n ≤ c.queue p) :
    ∃ z w, Walk c z ∧ z.status = .running ⟨w,.code k::rest,none⟩ ∧ w.store = ctx.store ∧ w.sig = ctx.sig ∧
      z.sent = c.sent ∧ (∀ i, w.rho i = ctx.rho i + if i=p then n else 0) ∧
      (∀ i, z.consumed i = c.consumed i + if i=p then n else 0) ∧ (∀ i, z.queue i = c.queue i - if i=p then n else 0) := by
  induction n generalizing ctx c with
  | zero => exact ⟨c,ctx,.refl,hs,rfl,rfl,rfl,by simp,by simp,by simp⟩
  | succ n ih =>
    let w := {ctx with rho := Function.update ctx.rho p (ctx.rho p+1)}
    let a : LC code s₀ out := {c with
      status := .running ⟨w,.code (takeN p n k)::rest,none⟩
      obs := Function.update c.obs p (max (c.obs p) (c.consumed p+1)),
      queue := Function.update c.queue p (c.queue p-1), consumed := Function.update c.consumed p (c.consumed p+1)}
    have op : c.opStep = some a := by
      rw [LConfig.opStep,hs]
      have sel := selectSelf p 1 true c.queue (by omega)
      simp [Code.prog,RunState.step,takeN,bstep,fireFrom,sel,a,w]; rfl
    have left : n ≤ a.queue p := by dsimp [a]; simp; omega
    obtain ⟨z,v,path,st,store,sig,sent,rho,cons,que⟩ := ih (c := a) (ctx := w) rfl left
    refine ⟨z,v,path.head op,st,store,sig,sent,?_,?_,?_⟩
    all_goals intro i; first | rw [rho] | rw [cons] | rw [que]
    all_goals by_cases eq : i=p <;> simp [a,w,eq,Function.update] <;> omega

/-- In particular, a freshly observed `recv n` debt can be paid from the
queue already present. The non-consuming readiness test is an actual step. -/
theorem recvPays (p : Fin d) (n : ℕ) {k : Code d S} {rest ctx} {c : LC code s₀ out}
    (hs : c.status = .running ⟨ctx,.code (.recv p n k)::rest,none⟩) (ready : n ≤ c.queue p) : Payable c p (c.consumed p+n) := by
  cases n with
  | zero => exact ⟨c,.refl,le_rfl⟩
  | succ n =>
    let a : LC code s₀ out := {c with
      status := .running ⟨ctx,.code (takeN p (n+1) k)::rest,none⟩
      obs := Function.update c.obs p (max (c.obs p) (c.consumed p+(n+1)))}
    have op : c.opStep = some a := by
      rw [LConfig.opStep,hs]; have sel := selectSelf p (n+1) false c.queue (by omega)
      simp [Code.prog,RunState.step,bstep,fireFrom,sel,a]; rfl
    obtain ⟨z,_,path,_,_,_,_,_,cons,_⟩ := takeRun p (n+1) (c := a) (ctx := ctx) (k := k) (rest := rest) rfl ready
    refine ⟨z,path.head op,?_⟩; rw [cons]; simp [a]

end EulerianLE.CheckReceive

namespace EulerianLE.LocalCertificate
open ObservationDrain
variable {d : ℕ} {O : Type} {P : NodeProg d O}
abbrev Counts (d : ℕ) := Fin d → ℕ
def inc (f : Counts d) (p : Fin d) := Function.update f p (f p+1)
def nextCount (g : Guard d) (f : Counts d) (p : Fin d) := if g.take then inc f p else f
def nextQueue (g : Guard d) (Q : Counts d) (p : Fin d) := if g.take then Function.update Q p (Q p-1) else Q

def Receipt (P : NodeProg d O) (s : P.State) (Q : Counts d) (g : Guard d) (p : Fin d) :=
  ∀ z : LConfig P, z.status = .running s → z.queue = nextQueue g Q p →
    Payable z p (z.consumed p + (max g.need 1 - if g.take then 1 else 0))

/-- A proof tree over the instructions, not over deliveries. Its children
cover every actual test result for every possible queue. A live guard gives
one finite delivery pattern which can advance the instruction. -/
inductive Tree (P : NodeProg d O) (K : ℕ) : P.State → Counts d → Counts d → Prop where
  | done {s σ ρ o} (step : P.step s = .complete o) (bal : ∑ i, σ i = ∑ i, ρ i) (full : ∀ i, σ i + ρ i = K) : Tree P K s σ ρ
  | tau {s σ ρ t} (step : P.step s = .tau t) (next : Tree P K t σ ρ) : Tree P K s σ ρ
  | send {s σ ρ i t} (step : P.step s = .send i t) (openPort : σ i + ρ i < K) (next : Tree P K t (inc σ i) ρ) : Tree P K s σ ρ
  | test {s σ ρ gs sc} (step : P.step s = .test gs none sc) (live : ∃ g ∈ gs, g.ports.Nonempty)
      (openPort : ∀ g ∈ gs, ∀ i ∈ g.ports, σ i + ρ i < K)
      (next : ∀ Q n g p, fireFrom Q gs 0 = some (n,g,p) → Tree P K (sc n p) σ (nextCount g ρ p))
      (pay : ∀ Q n g p, fireFrom Q gs 0 = some (n,g,p) → Receipt P (sc n p) Q g p) : Tree P K s σ ρ

private inductive Inv (P : NodeProg d O) (K : ℕ) (c : LConfig P) : Prop where
  | asleep : c.status = .asleep → (∀ p, c.sent p = 0 ∧ c.consumed p = 0) → Inv P K c
  | run {s} : c.status = .running s → Tree P K s c.sent c.consumed → Inv P K c
  | done {o} : c.status = .completed o → (∑ i, c.sent i = ∑ i, c.consumed i) → (∀ p, c.sent p+c.consumed p=K) → Inv P K c

private theorem stable {K c z} (start : Tree P K P.init (fun _ => 0) (fun _ => 0)) (inv : Inv P K c) (st : LStep P c z) : Inv P K z := by
  cases st with
  | wake e => cases inv with
    | asleep hs zero => apply Inv.run rfl; have a : c.sent = fun _ => 0 := funext fun p => (zero p).1; have b : c.consumed = fun _ => 0 := funext fun p => (zero p).2; change Tree _ _ _ c.sent c.consumed; rwa [a,b]
    | _ => simp_all
  | deliver i off => cases inv with
    | asleep h zero => exact .asleep h zero
    | run h t => exact .run h t
    | done h a b => exact .done h a b
  | op _ op => cases inv with
    | asleep hs _ | done hs _ _ => simp [LConfig.opStep,hs] at op
    | run hs tree => cases tree with
      | done e bal full => simp [LConfig.opStep,hs,e] at op; subst z; exact .done rfl bal full
      | tau e next => simp [LConfig.opStep,hs,e] at op; subst z; exact .run rfl next
      | send e _ next => simp [LConfig.opStep,hs,e] at op; subst z; exact .run rfl next
      | @test _ _ _ gs sc e _ _ next _ =>
        cases hf : fireFrom c.queue gs 0 with
        | none => simp [LConfig.opStep,hs,e,hf] at op
        | some v => obtain ⟨n,g,p⟩ := v; have t := next _ _ _ _ hf; cases ht : g.take <;> simp [LConfig.opStep,hs,e,hf,ht] at op <;> subst z <;> apply Inv.run rfl <;> simpa [nextCount,ht,inc] using t

private theorem invariant {K c} (start : Tree P K P.init (fun _ => 0) (fun _ => 0)) (hr : LReach P c) : Inv P K c := by
  induction hr with | refl => exact .asleep rfl (fun _ => ⟨rfl,rfl⟩) | tail _ st ih => exact stable start ih st

private theorem less {c : LConfig P} {p m n} (h : Payable c p n) (le : m ≤ n) : Payable c p m := by
  obtain ⟨z,walk,ok⟩ := h; exact ⟨z,walk,le.trans ok⟩

private theorem paid {K c z} (inv : Inv P K c) (op : c.opStep = some z) (i) (fresh : c.obs i < z.obs i) : Payable z i (z.obs i) := by
  cases inv with
  | asleep hs _ | done hs _ _ => simp [LConfig.opStep,hs] at op
  | run hs tree => cases tree with
    | done e _ _ | send e _ _ | tau e _ => simp [LConfig.opStep,hs,e] at op; subst z; exact (Nat.lt_irrefl _ fresh).elim
    | @test _ _ _ gs sc e _ _ _ pay =>
      cases hf : fireFrom c.queue gs 0 with
      | none => simp [LConfig.opStep,hs,e,hf] at op
      | some triple =>
        obtain ⟨n,g,p⟩ := triple; have recv := pay _ _ _ _ hf
        cases ht : g.take <;> simp [LConfig.opStep,hs,e,hf,ht] at op <;> subst z
        all_goals by_cases he : i=p
        all_goals try (simp [Function.update,he] at fresh; done)
        all_goals subst i; dsimp only at fresh ⊢; simp only [Function.update_self] at fresh ⊢
        all_goals apply less (recv _ rfl (by simp [nextQueue,ht]))
        all_goals simp [ht,Function.update]; omega

private theorem feed {s : P.State} {gs sc} (e : P.step s = .test gs none sc) {g : Guard d} (mem : g ∈ gs) {p} (port : p ∈ g.ports)
    (c : LConfig P) (hs : c.status = .running s) : ∃ z, Relation.ReflTransGen (LStep P) c z ∧ z.status = c.status ∧
      z.sent = c.sent ∧ z.consumed = c.consumed ∧ ∃ n g' q, fireFrom z.queue gs 0 = some (n,g',q) := by
  cases hf : fireFrom c.queue gs 0 with
  | some v => obtain ⟨n,g',q⟩ := v; exact ⟨c,.refl,rfl,rfl,rfl,_,_,_,hf⟩
  | none =>
    have lt : c.queue p < max g.need 1 := by by_contra! no; exact ChunkParallel.readyGuard g mem c.queue p port no 0 hf
    let a : LConfig P := {c with queue := inc c.queue p}
    have quiet : c.enabled = false := by simp [LConfig.enabled,hs,e,hf]
    have q : a.queue p = c.queue p+1 := by simp [a,inc]
    obtain ⟨z,walk,status,sent,cons,fire⟩ := feed e mem port a (show a.status = .running s from hs)
    exact ⟨z,walk.head (.deliver _ _ quiet),status,sent,cons,fire⟩
termination_by max g.need 1 - c.queue p
decreasing_by simp [inc]; omega

private def Finish (c : LConfig P) := ∃ z, Relation.ReflTransGen (LStep P) c z ∧ z.status.isDone = true
private theorem treeFinish {K s σ ρ} (tree : Tree P K s σ ρ) : ∀ c : LConfig P, c.status = .running s → c.sent = σ → c.consumed = ρ → Finish c := by
  induction tree with
  | @done _ _ _ o e _ _ =>
    intro c hs _ _; refine ⟨{c with status := .completed o},.single (.op _ _ ?_),rfl⟩; simp [LConfig.opStep,hs,e]
  | tau e _ ih =>
    intro c hs a b; obtain ⟨z,path,ok⟩ := ih {c with status := .running _} rfl a b
    exact ⟨z,path.head (.op _ _ (by simp [LConfig.opStep,hs,e])),ok⟩
  | @send _ _ _ i t e _ _ ih =>
    intro c hs a b; obtain ⟨z,path,ok⟩ := ih {c with status := .running t,sent := inc c.sent i} rfl (by simp [a]) b
    exact ⟨z,path.head (.op _ _ (by simp [LConfig.opStep,hs,e,inc])),ok⟩
  | @test s σ ρ gs sc e live _ _ _ ih =>
    intro c hs a b; obtain ⟨g,mem,p,port⟩ := live
    obtain ⟨y,path,status,sent,cons,n,g',q,fire⟩ := feed e mem port c hs
    let z : LConfig P := {y with
      status := .running (sc n q)
      queue := nextQueue g' y.queue q
      consumed := nextCount g' y.consumed q
      obs := Function.update y.obs q (max (y.obs q) (y.consumed q + max g'.need 1))}
    have op : y.opStep = some z := by cases ht : g'.take <;> simp [LConfig.opStep,status,hs,e,fire,ht,z,nextQueue,nextCount,inc]
    obtain ⟨w,tail,ok⟩ := ih _ _ _ _ fire z rfl (sent.trans a) (by simp [z,cons,b]); exact ⟨w,(path.tail (.op _ _ op)).trans tail,ok⟩

private theorem touchLt {c : LConfig P} {K} (inv : Inv P K c) (p) (touch : c.Touches p) : c.sent p + c.consumed p < K := by
  cases inv with
  | asleep h _ | done h _ _ => simp [LConfig.Touches,h] at touch
  | run hs tree => cases tree with
    | done e _ _ | tau e _ => simp [LConfig.Touches,hs,e,Instr.Touches] at touch
    | send e lt _ => simp only [LConfig.Touches,hs,e,Instr.Touches] at touch; subst p; exact lt
    | test e _ ports _ _ => simp only [LConfig.Touches,hs,e,Instr.Touches] at touch; obtain ⟨_,mem,port⟩ := touch; exact ports _ mem p port

theorem conditions {K : ℕ} (start : Tree P K P.init (fun _ => 0) (fun _ => 0)) : LocalCond1 P ∧ LocalCond2 P K ∧ LocalCond3 P := by
  have final {c : LConfig P} (hr : LReach P c) (hd : c.status.isDone = true) :
      (∑ p, c.sent p = ∑ p, c.consumed p) ∧ (∀ p, c.sent p+c.consumed p=K) := by
    cases invariant start hr with
    | done _ bal full => exact ⟨bal,full⟩
    | _ => simp_all [Status.isDone]
  refine ⟨fun _ hr hd => (final hr hd).1,?_,ObservationDrain.ofNew (fun _ _ hr => paid (invariant start hr))⟩
  intro c hr p; constructor
  · intro ht; have finish : Finish c := by
      cases invariant start hr with
      | done h _ _ => exact ⟨_,.refl,by simp [h,Status.isDone]⟩
      | run h tree => exact treeFinish tree _ h rfl rfl
      | asleep h zero => obtain ⟨z,path,ok⟩ := treeFinish start {c with status := .running P.init} rfl (funext fun p => (zero p).1) (funext fun p => (zero p).2); exact ⟨z,path.head (.wake _ h),ok⟩
    obtain ⟨z,path,ok⟩ := finish; have full := (final (hr.trans path) ok).2 p
    suffices z.sent p+z.consumed p = c.sent p+c.consumed p by omega
    clear ok full; induction path with
    | refl => rfl
    | tail path st ih => cases st with
      | wake | deliver => exact ih
      | op _ op => rcases localOpCount op p with eq|⟨_,touch⟩; exact eq.trans ih; exact (ht _ path _ op touch).elim
  · intro full z path y op touch; have openPort := touchLt (invariant start (hr.trans path)) p touch
    suffices c.sent p+c.consumed p ≤ z.sent p+z.consumed p by omega
    clear op touch openPort; induction path with
    | refl => rfl
    | tail _ st ih => cases st with
      | wake | deliver => exact ih
      | op _ op => rcases localOpCount op p with eq|⟨eq,_⟩ <;> omega

end EulerianLE.LocalCertificate

namespace EulerianLE.CheckInstructions
open LocalCertificate ObservationDrain
variable {d : ℕ} {S O : Type} {code : Code d S} {s₀ : S} {out : Ctx d S → O}

abbrev At (code : Code d S) (s₀ : S) (out : Ctx d S → O) (ctx : Ctx d S) (stk : List (Frame d S)) :=
  Tree (code.prog s₀ out) 4 ⟨ctx,stk,none⟩ ctx.sig ctx.rho

private theorem firedOne {Q : Counts d} {g : Guard d} {n g' p} (h : fireFrom Q [g] 0 = some (n,g',p)) : n=0 ∧ g'=g ∧ g.select Q = some p := by
  cases e : g.select Q with
  | none => simp [fireFrom,e] at h
  | some i => simp [fireFrom,e] at h; obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨rfl,rfl,rfl⟩

theorem oneTest {P : NodeProg d O} {st : P.State} {σ ρ : Counts d} {g : Guard d} {sc : ℕ → Fin d → P.State}
    (step : P.step st = .test [g] none sc) (live : g.ports.Nonempty) (slack : ∀ i ∈ g.ports, σ i+ρ i<4)
    (next : ∀ Q p, g.select Q = some p → Tree P 4 (sc 0 p) σ (nextCount g ρ p))
    (pay : ∀ Q p, g.select Q = some p → Receipt P (sc 0 p) Q g p) : Tree P 4 st σ ρ := by
  apply Tree.test step ⟨g,by simp,live⟩ (by simpa using slack)
  · intro Q n g' p h; obtain ⟨rfl,rfl,sel⟩ := firedOne h; exact next Q p sel
  · intro Q n g' p h; obtain ⟨rfl,rfl,sel⟩ := firedOne h; exact pay Q p sel

def addN (f : Counts d) (i : Fin d) (n : ℕ) := Function.update f i (f i+n)
@[simp] theorem addZero (f : Counts d) (i : Fin d) : addN f i 0 = f := by simp [addN]
@[simp] theorem addNext (f : Counts d) (i : Fin d) (n : ℕ) : addN (inc f i) i n = addN f i (n+1) := by
  funext p; by_cases h : p=i <;> simp [addN,inc,Function.update,h] <;> omega

private theorem selOne {Q : Counts d} {i p : Fin d} {n t} (h : (Guard.mk n {i} t).select Q = some p) : p=i ∧ max n 1 ≤ Q p := by
  have ok := List.find?_some h; simp only [Bool.and_eq_true,decide_eq_true_eq,Finset.mem_singleton] at ok; exact ok

theorem takeTree {k : Code d S} {rest ctx} (i : Fin d) (n : ℕ) (space : ctx.sig i + ctx.rho i + n ≤ 4)
    (after : At code s₀ out {ctx with rho := addN ctx.rho i n} (.code k::rest)) :
    At code s₀ out ctx (.code (takeN i n k)::rest) := by
  induction n generalizing ctx with
  | zero => simpa [takeN] using after
  | succ n ih =>
    apply oneTest (g := ⟨1,{i},true⟩) rfl (by simp) (by simpa using (show ctx.sig i+ctx.rho i<4 by omega))
    · intro Q p sel; obtain ⟨rfl,_⟩ := selOne sel
      change At code s₀ out {ctx with rho := inc ctx.rho p} (.code (takeN p n k)::rest)
      apply ih; simp [inc]; omega
      simpa using after
    · intro Q p sel z _ _; exact ⟨_,.refl,le_rfl⟩

theorem recvTree {k : Code d S} {rest ctx} (i : Fin d) (n : ℕ) (space : ctx.sig i + ctx.rho i + n ≤ 4)
    (after : At code s₀ out {ctx with rho := addN ctx.rho i n} (.code k::rest)) :
    At code s₀ out ctx (.code (.recv i n k)::rest) := by
  cases n with
  | zero => apply Tree.tau rfl; simpa using after
  | succ n =>
    apply oneTest (g := ⟨n+1,{i},false⟩) rfl (by simp) (by simpa using (show ctx.sig i+ctx.rho i<4 by omega))
    · intro Q p sel; obtain ⟨rfl,_⟩ := selOne sel; exact takeTree _ _ space after
    · intro Q p sel z hs hq; obtain ⟨rfl,ready⟩ := selOne sel
      have pos : n+1 ≤ z.queue p := by rw [hq]; exact le_trans (le_max_left _ _) ready
      obtain ⟨y,_,path,_,_,_,_,_,cons,_⟩ := CheckReceive.takeRun p (n+1) hs pos
      exact ⟨y,path,by rw [cons]; simp⟩

theorem sendTree {code : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O} {k rest ctx} (i : Fin d) (n : ℕ)
    (space : ctx.sig i + ctx.rho i + n ≤ 4) (after : At code s₀ out {ctx with sig := addN ctx.sig i n} (.code k::rest)) :
    At code s₀ out ctx (.code (sendN i n k)::rest) := by
  induction n generalizing ctx with
  | zero => simpa [sendN] using after
  | succ n ih => apply Tree.send rfl (by omega); change At code s₀ out {ctx with sig := inc ctx.sig i} (.code (sendN i n k)::rest)
                 apply ih; simp [inc]; omega
                 simpa using after

end EulerianLE.CheckInstructions

namespace EulerianLE.CheckProbeLoop
open CheckProbe CheckInstructions LocalCertificate
variable {d : ℕ} {O : Type} {code : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O}

private def loop (k : Code d (Store d)) := Code.loop (fun (ctx : Ctx d (Store d)) => (firstUnclassified ctx.store).isSome) probeIter k

theorem certify {ctx : Ctx d (Store d)} {k rest} (ledger : Ledger ctx.store ctx.sig ctx.rho)
    (after : ∀ w : Ctx d (Store d), w.store.pi = ctx.store.pi → Ledger w.store w.sig w.rho → firstUnclassified w.store = none → At code s₀ out w (.code k::rest)) :
    At code s₀ out ctx (.code (loop k)::rest) := by
  cases pick : firstUnclassified ctx.store with
  | none => apply Tree.tau (by simp [Code.prog,RunState.step,bstep,loop,pick]; rfl); exact after ctx rfl ledger pick
  | some i =>
    have hi : ctx.store.pcls i = .unclassified := by simpa using List.find?_some pick
    have empty (p) (hp : ctx.store.pcls p = .unclassified) : ctx.sig p = 0 ∧ ctx.rho p = 0 := by
      have ne : p ∉ ends ctx.store.W := by rw [ledger.classified,hp]; decide
      have noL : p ∉ ctx.store.W.map Prod.fst := by rintro h; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact ne (List.mem_flatMap.mpr ⟨a,ha,by simp⟩)
      have noR : p ∉ ctx.store.W.map Prod.snd := by rintro h; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact ne (List.mem_flatMap.mpr ⟨a,ha,by simp⟩)
      exact ⟨by simp [ledger.sent,hp,noL],by simp [ledger.consumed,hp,noR]⟩
    let t := {ctx.store with probed := Function.update ctx.store.probed i true}
    let u : Ctx d (Store d) := ⟨t,addN ctx.sig i 2,ctx.rho⟩
    let finish : Fin d → Code d (Store d) := fun j => if j=i then Code.set (fun s : Store d => {s with pcls := Function.update s.pcls i .counting}) .done else
          .set (fun s => {s with pcls := Function.update (Function.update s.pcls i .nonCounting) j .nonCounting,W := s.W ++ [(i,j)]}) .done
    let wait : Code d (Store d) := .waitAt 2 (unclassifiedSet ctx.store) fun j => .recv j 2 (finish j)
    apply Tree.tau (by simp [Code.prog,RunState.step,bstep,loop,pick]; rfl); apply Tree.tau (by simp [Code.prog,RunState.step,bstep,probeIter,pick]; rfl)
    apply Tree.tau rfl
    apply sendTree (i := i) (n := 2) (by have h := empty i hi; change ctx.sig i + ctx.rho i + 2 ≤ 4; omega)
    change At code s₀ out u (.code wait :: .code (loop k) :: rest)
    let g : Guard d := ⟨2,unclassifiedSet ctx.store,false⟩
    have hi' : i ∈ g.ports := by simp [g,unclassifiedSet,hi]
    have room {p} (mem : p ∈ g.ports) : u.sig p + u.rho p + 2 ≤ 4 := by
      have hp : ctx.store.pcls p = .unclassified := by simpa [g,unclassifiedSet] using mem
      obtain ⟨h1,h2⟩ := empty p hp; by_cases e : p=i
      · subst p; simp [u,addN,h1,h2]
      · simp [u,addN,Function.update,e,h1,h2]
    apply oneTest (g := g) rfl ⟨i,hi'⟩ (fun p hp => by have := room hp; omega)
    · intro Q j sel; have hit := List.find?_some sel; simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
      have hj : ctx.store.pcls j = .unclassified := by simpa [g,unclassifiedSet] using hit.1
      apply recvTree j 2 (room hit.1)
      let next : Ctx d (Store d) := ⟨mark ctx.store i j,addN ctx.sig i 2,addN ctx.rho j 2⟩
      have l : Ledger next.store next.sig next.rho := advance ledger i j hi hj
      have decrease : (unclassifiedSet next.store).card < (unclassifiedSet ctx.store).card := decreases _ _ _ hi
      have piSame : next.store.pi = ctx.store.pi := by simp [next,mark]; split <;> rfl
      have tailTree := certify (ctx := next) (k := k) (rest := rest) l (fun w hp => after w (hp.trans piSame))
      have resume : At code s₀ out next (.code .done :: .code (loop k) :: rest) := Tree.tau rfl tailTree
      by_cases e : j=i <;> simp only [finish,e,↓reduceIte] <;> apply Tree.tau rfl <;> simpa [next,mark,t,u,e] using resume
    · intro Q j sel z hz hq; have hit := List.find?_some sel; simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
      have ready : 2 ≤ z.queue j := by rw [hq]; exact hit.2
      exact CheckReceive.recvPays j 2 hz ready
termination_by (unclassifiedSet ctx.store).card

end EulerianLE.CheckProbeLoop

namespace EulerianLE.ChunkORBudget

variable {d : ℕ} {S : Type}

def unit (i p : Fin d) : ℕ := if p = i then 1 else 0

/-- Remaining sends plus consumptions at the two ports, by program point. -/
def budget (i j : Fin d) (l : ORLine d) (p : Fin d) : ℕ :=
  let a := unit i p
  let b := unit j p
  match l with
  | .i3 | .p3 _ | .f1 _ | .p11 => 2*a + 2*b
  | .i4 | .i6 | .i11 => 2*a + b
  | .i7 | .f2 _ => a + b
  | .i8 | .i13 => a
  | .p12s => b
  | .i12 => 2*a
  | .f1s s _ => if s = i then a + 2*b else 2*a + b
  | .f2s s _ => if s = i then b else a
  | .p11s => a + 2*b
  | .p12 => 2*b
  | .ret _ => 0

/-- Remaining global number of sends (independent of which guards win). -/
def sends : ORLine d → ℕ
  | .i3 | .p3 _ | .f1 _ | .f1s _ _ | .p11 | .p11s => 2
  | .i4 | .i6 | .i7 | .i11 | .i12 | .f2 _ | .f2s _ _ | .p12 | .p12s => 1
  | _ => 0

private def Legal (i j : Fin d) : ORLine d → Prop
  | .f1 s | .f1s s _ | .f2s s _ => s = i ∨ s = j
  | _ => True

variable (i j : Fin d) (k : OrOut → Code d S) (rest : List (Frame d S))

/-- A step either reaches the return continuation (zero obligations) or the next
OR line with the certified remaining budget. No equality test on code needed. -/
private def At (stack : List (Frame d S)) (left : Fin d → ℕ) (ns : ℕ) : Prop :=
  (∃ l, stack = .orf ⟨i,j,l⟩ k :: rest ∧ Legal i j l ∧ left = budget i j l ∧ ns = sends l) ∨
  (∃ o, stack = .code (k o) :: rest ∧ left = (fun _ => 0) ∧ ns = 0)

private def Certified (ctx : Ctx d S) (l : ORLine d) : BStep d S → Prop
  | .tau c stack => c = ctx ∧ At i j k rest stack (budget i j l) (sends l)
  | .send q c stack => c.sig = Function.update ctx.sig q (ctx.sig q + 1) ∧ c.rho = ctx.rho ∧
      ∃ left ns, At i j k rest stack left ns ∧ sends l = ns+1 ∧
        ∀ p, budget i j l p = left p + unit q p
  | .block g f =>
      (∀ q ∈ g.ports, 0 < budget i j l q) ∧
      ∀ q ∈ g.ports, let nxt := f q
        nxt.1.sig = ctx.sig ∧ nxt.1.rho = (if g.take then Function.update ctx.rho q (ctx.rho q + 1) else ctx.rho) ∧
        ∃ left, At i j k rest nxt.2 left (sends l) ∧
          ∀ p, budget i j l p = left p + (if g.take then unit q p else 0)
  | _ => False

private theorem nextLine (l : ORLine d) (h : Legal i j l) :
    At i j k rest (.orf ⟨i,j,l⟩ k :: rest) (budget i j l) (sends l) :=
  Or.inl ⟨l,rfl,h,rfl,rfl⟩

private theorem certified (ctx : Ctx d S) (l : ORLine d) (ne : i ≠ j) (h : Legal i j l) :
    Certified i j k rest ctx l (orStep ctx ⟨i,j,l⟩ k rest) := by
  cases l <;> simp only [Legal] at h
  all_goals try (rcases h with rfl | rfl)
  all_goals simp only [orStep,BStep.takeAt,BStep.sendAt,Certified, true_and]
  all_goals first
    | exact Or.inr ⟨_,rfl,rfl,rfl⟩
    | (refine ⟨_,_,nextLine _ _ _ _ _ ?_,?_,?_⟩ <;> simp_all [Legal,budget,sends,unit] <;> intros <;> split_ifs <;> omega)
    | (constructor
       · intro q hq; simp only [Finset.mem_insert,Finset.mem_singleton] at hq
         first | subst q | rcases hq with rfl|rfl
         all_goals simp [budget,unit,ne,ne.symm]
       · intro q hq; simp only [Finset.mem_insert,Finset.mem_singleton] at hq
         first | subst q | rcases hq with rfl|rfl
         all_goals simp only [↓reduceIte, Bool.false_eq_true, ne, ne.symm, false_or, true_or]
         all_goals repeat' split
         all_goals simp only [true_and] at *
         all_goals refine ⟨_, nextLine _ _ _ _ _ ?_,?_⟩ <;> simp_all [Legal,budget,unit] <;> intros <;> split_ifs <;> omega)

abbrev Snapshot (d : ℕ) (S : Type) := Ctx d S × List (Frame d S)

/-- Follow a branch while its current frame is the designated OR call. A
blocked branch advances only at a selected port of its actual guard. Ignoring
queue lengths here admits *more* traces, so the budget does not assume a
particular arrival pattern or a fair scheduler. -/
def BranchMove (x y : Snapshot d S) : Prop :=
  (∃ l, x.2 = .orf ⟨i,j,l⟩ k :: rest) ∧
  match bstep x.1 x.2 with
  | .tau c stack | .send _ c stack => y = (c,stack)
  | .block g f => ∃ q ∈ g.ports, y = f q
  | _ => False

private theorem sumBump (f : Fin d → ℕ) (q : Fin d) :
    (∑ p, Function.update f q (f q + 1) p) = (∑ p, f p) + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ _), ← Finset.sum_erase_add _ f (Finset.mem_univ q), Finset.sdiff_singleton_eq_erase]; omega

private def Inv (ctx : Ctx d S) (x : Snapshot d S) := ∃ left ns,
  At i j k rest x.2 left ns ∧
  (∀ p, x.1.sig p + x.1.rho p + left p = ctx.sig p + ctx.rho p + 2*unit i p + 2*unit j p) ∧
  (∑ p, x.1.sig p) + ns = (∑ p, ctx.sig p) + 2

private theorem advance {ctx : Ctx d S} (ne : i ≠ j) {x y : Snapshot d S}
    (inv : Inv i j k rest ctx x) (mv : BranchMove i j k rest x y) : Inv i j k rest ctx y := by
  obtain ⟨c,stack⟩ := x
  obtain ⟨left,ns,atX,bal,nsum⟩ := inv
  obtain ⟨⟨l,hs⟩,step⟩ := mv; change stack = _ at hs; subst stack
  rcases atX with ⟨l',he,leg,rfl,rfl⟩|⟨_,he,_,_⟩
  · simp only [List.cons.injEq,Frame.orf.injEq,ORState.mk.injEq,and_true,true_and] at he; subst l'
    have cert := certified i j k rest c l ne leg
    change (match orStep c ⟨i,j,l⟩ k rest with
      | .tau c' st | .send _ c' st => y = (c',st)
      | .block g f => ∃ q ∈ g.ports, y = f q
      | _ => False) at step
    cases eq : orStep c ⟨i,j,l⟩ k rest with
    | finished | halt => simp [eq] at step
    | tau c' st =>
      simp only [eq] at step; subst y; rw [eq] at cert; obtain ⟨rfl,atY⟩ := cert
      exact ⟨_,_,atY,bal,nsum⟩
    | send q c' st =>
      simp only [eq] at step; subst y; rw [eq] at cert
      obtain ⟨sig,rho,rem,ns,atY,hs,hp⟩ := cert
      refine ⟨rem,ns,atY,?_,?_⟩
      · intro p; specialize bal p; specialize hp p
        dsimp only at bal ⊢; rw [sig,rho]; by_cases h : p = q <;> simp_all [unit,Function.update]
        all_goals omega
      · dsimp only at nsum ⊢; rw [sig,sumBump]; omega
    | block g f =>
      rw [eq] at cert; simp only [eq] at step; obtain ⟨q,hq,rfl⟩ := step
      obtain ⟨sig,rho,rem,atY,hp⟩ := cert.2 q hq
      refine ⟨rem,_,atY,?_,by rw [sig]; exact nsum⟩
      intro p; specialize bal p; specialize hp p; dsimp only at bal
      rw [sig,rho]; cases ht : g.take <;> by_cases h : p = q <;> simp_all [unit,Function.update]
      all_goals omega
  · simp at he

/-- At return, every OR role has sent twice in total and used each endpoint
exactly twice (counting sends plus consumptions), even for arbitrary incoming
pulses. The counters may start nonzero, as they do in the relay chunk. -/
theorem returned (ctx : Ctx d S) (role : ORRole) (ne : i ≠ j) {ctx' : Ctx d S} {o : OrOut}
    (run : Relation.ReflTransGen (BranchMove i j k rest)
      (ctx,.orf ⟨i,j,role.start⟩ k :: rest) (ctx',.code (k o) :: rest)) :
    (∑ p, ctx'.sig p) = (∑ p, ctx.sig p) + 2 ∧
    ∀ p, ctx'.sig p + ctx'.rho p = ctx.sig p + ctx.rho p +
      (if p = i then 2 else 0) + (if p = j then 2 else 0) := by
  have initial : Inv i j k rest ctx (ctx,.orf ⟨i,j,role.start⟩ k :: rest) := by
    refine ⟨_,_,nextLine i j k rest role.start (by cases role <;> trivial),?_,?_⟩
    · intro p; cases role <;> simp [ORRole.start,budget]; all_goals omega
    · cases role <;> rfl
  have extend {y} (r : Relation.ReflTransGen (BranchMove i j k rest) (ctx,.orf ⟨i,j,role.start⟩ k :: rest) y) : Inv i j k rest ctx y := by
    induction r with
    | refl => exact initial
    | tail _ mv ih => exact advance i j k rest ne ih mv
  obtain ⟨rem,ns,atY,hp,hn⟩ := extend run
  rcases atY with ⟨_,he,_,_,_⟩|⟨_,_,rfl,rfl⟩
  · simp at he
  · refine ⟨hn,?_⟩; intro p; specialize hp p
    by_cases hi : p = i <;> by_cases hj : p = j <;> simpa [unit,hi,hj] using hp

/-- Each nonconsuming OR peek asks for one pulse. Regardless of the contents
of the shared context when this branch next runs, its next guard consumes at
exactly the port just selected. Other branches' interleaving is a separate
obligation of the parallel caller. -/
theorem takeAfterPeek (ctx nextCtx : Ctx d S) (l : ORLine d) {g f} (peek : orStep ctx ⟨i,j,l⟩ k rest = .block g f)
    (readOnly : g.take = false) (q : Fin d) (mem : q ∈ g.ports) : g.need = 1 ∧
    ∃ next, bstep nextCtx (f q).2 = .block ⟨1,{q},true⟩ next := by
  cases l <;> simp [orStep,BStep.takeAt,BStep.sendAt] at peek
  all_goals obtain ⟨rfl,rfl⟩ := peek
  all_goals try contradiction
  all_goals refine ⟨rfl,?_⟩; simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  case p3 bit => cases bit <;> by_cases hi : q = i <;> by_cases hj : q = j <;> simp_all [bstep,orStep,BStep.takeAt]
  all_goals by_cases hi : q = i <;> by_cases hj : q = j <;> simp_all [bstep,orStep,BStep.takeAt]

/-- A finite execution of one branch to completion. The shared context is
chosen afresh at each instruction: this deliberately includes interleavings
with other branches which write the shared store or counters. -/
inductive Executes {d : ℕ} {S : Type} : List (Frame d S) → (Fin d → ℕ) → ℕ → Prop where
  /-- An early halt abandons other branches. Give it arbitrary charges so a
      fixed-budget certificate also excludes every reachable abort. -/
  | abort {st ctx b n} (h : bstep ctx st = .halt) : Executes st b n
  | done {st ctx} (h : bstep ctx st = .finished) : Executes st (fun _ => 0) 0
  | tau {st ctx c st' b n} (h : bstep ctx st = .tau c st') (next : Executes st' b n) : Executes st b n
  | send {st ctx c st' q b n} (h : bstep ctx st = .send q c st') (next : Executes st' b n) :
      Executes st (fun p => b p + unit q p) (n+1)
  | test {st ctx g f q b n} (h : bstep ctx st = .block g f) (mem : q ∈ g.ports) (next : Executes (f q).2 b n) :
      Executes st (fun p => b p + (if g.take then unit q p else 0)) n

def Pays {d : ℕ} {S : Type} (st : List (Frame d S)) (b : Fin d → ℕ) (n : ℕ) :=
  ∀ charged sent, Executes st charged sent → charged = b ∧ sent = n

/-- A returning OR frame can be used as a subroutine. A context write by an
unrelated branch between operations cannot invalidate the accounting. -/
theorem paysCall (ne : i ≠ j) (role : ORRole) {b : Fin d → ℕ} {n : ℕ}
    (cont : ∀ o, Pays (.code (k o) :: rest) b n) : Pays (.orf ⟨i,j,role.start⟩ k :: rest)
      (fun p => b p + (if p = i then 2 else 0) + (if p = j then 2 else 0)) (n+2) := by
  have general {st : List (Frame d S)} {charged sent} (exec : Executes st charged sent) : ∀ left ns,
      At i j k rest st left ns → charged = (fun p => b p + left p) ∧ sent = n + ns := by
    induction exec with
    | @abort st ctx b' n' h =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert; contradiction
      · simpa using cont o _ _ (.abort h)
    | @done st ctx h =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert; contradiction
      · simpa using cont o _ _ (.done h)
    | @tau st ctx c st' charged sent h tail ih =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        exact ih _ _ cert.2
      · simpa using cont o _ _ (.tau h tail)
    | @send st ctx c st' q charged sent h tail ih =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        obtain ⟨_,_,left,ns,atY,hn,hp⟩ := cert
        obtain ⟨rfl,rfl⟩ := ih _ _ atY
        simp [hp,hn,Nat.add_assoc]
      · simpa using cont o _ _ (.send h tail)
    | @test st ctx g f q charged sent h mem tail ih =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        obtain ⟨_,_,left,atY,hp⟩ := cert.2 q mem
        obtain ⟨rfl,rfl⟩ := ih _ _ atY
        simp [hp,Nat.add_assoc]
      · simpa using cont o _ _ (.test h mem tail)
  intro charged sent exec
  obtain ⟨rfl,rfl⟩ := general exec _ _ (nextLine i j k rest role.start (by cases role <;> trivial))
  constructor
  · funext p; cases role <;> by_cases hp : p = i <;> by_cases hq : p = j <;> simp [budget,unit,ORRole.start,hp,hq] <;> omega
  · cases role <;> rfl

/-- A prefix may stop just before a test and reserve one operation at *any*
port of its guard. This accounts for syntactic inspection even when another
branch wins the actual test. -/
inductive Demand {d : ℕ} {S : Type} : List (Frame d S) → (Fin d → ℕ) → Prop where
  | stop {st} : Demand st (fun _ => 0)
  | inspect {st ctx g f p} (h : bstep ctx st = .block g f) (mem : p ∈ g.ports) : Demand st (unit p)
  | tau {st ctx c st' b} (h : bstep ctx st = .tau c st') (next : Demand st' b) : Demand st b
  | send {st ctx c st' q b} (h : bstep ctx st = .send q c st') (next : Demand st' b) :
      Demand st (fun p => b p + unit q p)
  | test {st ctx g f q b} (h : bstep ctx st = .block g f) (mem : q ∈ g.ports) (next : Demand (f q).2 b) :
      Demand st (fun p => b p + (if g.take then unit q p else 0))

def Covers {d : ℕ} {S : Type} (st : List (Frame d S)) (b : Fin d → ℕ) := ∀ a, Demand st a → ∀ p, a p ≤ b p

theorem coversCall (ne : i ≠ j) (role : ORRole) {b : Fin d → ℕ}
    (cont : ∀ o, Covers (.code (k o) :: rest) b) : Covers (.orf ⟨i,j,role.start⟩ k :: rest)
      (fun p => b p + (if p = i then 2 else 0) + (if p = j then 2 else 0)) := by
  have upper {st : List (Frame d S)} {charged} (ex : Demand st charged) : ∀ left ns,
      At i j k rest st left ns → ∀ p, charged p ≤ b p + left p := by
    induction ex with
    | stop => intros; exact Nat.zero_le _
    | @inspect st ctx g f q h mem =>
      intro left ns ok p; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        have pos := cert.1 q mem; by_cases eq : p = q <;> simp_all [unit] <;> omega
      · simpa using cont o _ (.inspect h mem) p
    | @tau st ctx c st' charged h tail ih =>
      intro left ns ok p; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert; exact ih _ _ cert.2 p
      · simpa using cont o _ (.tau h tail) p
    | @send st ctx c st' q charged h tail ih =>
      intro left ns ok p; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        obtain ⟨_,_,left,ns,atY,_,hp⟩ := cert; have := ih _ _ atY p; rw [hp]; dsimp only; omega
      · simpa using cont o _ (.send h tail) p
    | @test st ctx g f q charged h mem tail ih =>
      intro left ns ok p; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        obtain ⟨_,_,left,atY,hp⟩ := cert.2 q mem; have := ih _ _ atY p; rw [hp]; dsimp only; omega
      · simpa using cont o _ (.test h mem tail) p
  intro charged ex p; have h := upper ex _ _ (nextLine i j k rest role.start (by cases role <;> trivial)) p
  cases role <;> by_cases hi : p=i <;> by_cases hj : p=j <;> simp_all [unit,budget,ORRole.start] <;> omega

end EulerianLE.ChunkORBudget

namespace EulerianLE.RelayBranchBudget
open ChunkORBudget
variable {d : ℕ} {S : Type}
private abbrev Stack (d : ℕ) (S : Type) := List (Frame d S)

private theorem pureStep {st : Stack d S} {b n} (h : ∀ ctx, ∃ c st', bstep ctx st = .tau c st' ∧ Pays st' b n) : Pays st b n := by
  intro _ _ ex; cases ex with
  | @abort _ ctx _ _ eq | @done _ ctx eq | @send _ ctx _ _ _ _ _ eq _ | @test _ ctx _ _ _ _ _ eq _ _ => obtain ⟨_,_,e,_⟩ := h ctx; rw [e] at eq; contradiction
  | @tau _ ctx _ _ _ _ eq tail => obtain ⟨_,_,e,pay⟩ := h ctx; rw [e] at eq; cases eq; exact pay _ _ tail

private theorem empty : Pays ([] : Stack d S) (fun _ => 0) 0 := by
  intro _ _ h; cases h <;> simp_all [bstep]
private theorem doneCode : Pays ([.code .done] : Stack d S) (fun _ => 0) 0 :=
  pureStep fun _ => ⟨_,_,rfl,empty⟩

private theorem paysSend (p : Fin d) {k : Code d S} {b n} (h : Pays [.code k] b n) :
    Pays [.code (.send p k)] (fun q => b q + unit p q) (n+1) := by
  intro _ _ ex; cases ex with
  | abort eq | done eq | tau eq | test eq => simp [bstep,BStep.sendAt] at eq
  | send eq tail => simp [bstep,BStep.sendAt] at eq; obtain ⟨rfl,rfl,rfl⟩ := eq; obtain ⟨rfl,rfl⟩ := h _ _ tail; exact ⟨rfl,rfl⟩

private theorem paysBlock {st : Stack d S} {b n} (h : ∀ ctx, ∃ (g : Guard d) (f : Fin d → Ctx d S × Stack d S), bstep ctx st = .block g f ∧
    ∀ q ∈ g.ports, ∃ left, Pays (f q).2 left n ∧ ∀ p, b p = left p + (if g.take then unit q p else 0)) : Pays st b n := by
  intro _ _ ex; cases ex with
  | @abort _ ctx _ _ eq | @done _ ctx eq | @tau _ ctx _ _ _ _ eq _ | @send _ ctx _ _ _ _ _ eq _ => obtain ⟨_,_,e,_⟩ := h ctx; rw [e] at eq; contradiction
  | @test _ ctx _ _ q _ _ eq mem tail =>
    obtain ⟨_,_,e,pay⟩ := h ctx; rw [e] at eq; cases eq
    obtain ⟨left,ok,hp⟩ := pay q mem; obtain ⟨rfl,rfl⟩ := ok _ _ tail; exact ⟨funext (fun p => (hp p).symm),rfl⟩

def bump (i j : Fin d) (m : ℕ) : Fin d → ℕ := fun p => m*unit i p + m*unit j p
private theorem bumpSwap (i j : Fin d) (m : ℕ) : bump i j m = bump j i m := by funext p; exact Nat.add_comm _ _
private theorem forward (i j : Fin d) (k : Code d S) (m n) (pay : Pays [.code k] (bump i j m) n) :
    Pays [.code (.consumeAt {i,j} fun s => .send (if s = i then j else i) k)] (bump i j (m+1)) (n+1) := by
  apply paysBlock; intro ctx; refine ⟨_,_,rfl,?_⟩; intro q mem
  change q ∈ ({i,j} : Finset (Fin d)) at mem
  refine ⟨_,paysSend (if q = i then j else i) pay,?_⟩
  intro p; simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with mem|mem <;> subst q <;> by_cases eq : i = j <;> by_cases hi : p = i <;> by_cases hj : p = j <;>
    simp_all [bump,unit,eq_comm] <;> omega

theorem callRole (a : Fin d × Fin d) (i j : Fin d) (ne : i ≠ j) (role : ORRole) :
    Pays [.code (.orCall role i j (fun o => .set (setOut a o) .done))] (bump i j 2) 2 := by
  apply pureStep; intro ctx; refine ⟨_,_,rfl,?_⟩
  have ret (o : OrOut) : Pays (d := d) [.code (.set (setOut a o) .done)] (fun _ => 0) 0 :=
    pureStep fun _ => ⟨_,_,rfl,doneCode⟩
  have pay := paysCall i j _ [] ne role ret
  convert pay using 1
  funext p; by_cases hi : p=i <;> by_cases hj : p=j <;> simp [bump,unit,hi,hj]

private abbrev call (a : Fin d × Fin d) (i j : Fin d) (ne : i ≠ j) (bit : Bool) := callRole a i j ne (.participant bit)

/-- Two forwards, then a participant OR call. The branch may reverse its OR
orientation, and read a shared store written by other branches. Its completed
trace always contributes four sends in all and four actions per endpoint. -/
theorem relayPays (i j : Fin d) (ne : i ≠ j) :
    Pays [.code (relayBranch (i,j))] (fun p => (if p=i then 4 else 0) + (if p=j then 4 else 0)) 4 := by
  suffices h : Pays [.code (relayBranch (i,j))] (bump i j 4) 4 by
    convert h using 1; funext p; by_cases hi : p=i <;> by_cases hj : p=j <;> simp [bump,unit,hi,hj]
  unfold relayBranch
  apply forward i j _ 3 3; apply forward i j _ 2 2
  apply pureStep; intro ctx; refine ⟨_,_,rfl,?_⟩
  dsimp only; split
  · apply pureStep; intro v; refine ⟨_,_,rfl,?_⟩; rw [bumpSwap i j]; exact call (i,j) j i ne.symm false
  · apply pureStep; intro v; refine ⟨_,_,rfl,?_⟩
    apply paysBlock; intro w; refine ⟨_,_,rfl,?_⟩; intro q _; refine ⟨bump i j 2,?_,by simp⟩
    apply pureStep; intro u; refine ⟨_,_,rfl,?_⟩
    split <;> simp [ne,ne.symm] <;> first | exact call (i,j) i j ne _ | (rw [bumpSwap i j]; exact call (i,j) j i ne.symm _)

private theorem pureCover {st : Stack d S} {b} (h : ∀ ctx, ∃ c st', bstep ctx st = .tau c st' ∧ Covers st' b) : Covers st b := by
  intro _ ex p; cases ex with
  | stop => exact Nat.zero_le _
  | @inspect _ ctx _ _ _ eq _ | @send _ ctx _ _ _ _ eq _ | @test _ ctx _ _ _ _ eq _ _ => obtain ⟨_,_,e,_⟩ := h ctx; rw [e] at eq; contradiction
  | @tau _ ctx _ _ _ eq tail => obtain ⟨_,_,e,pay⟩ := h ctx; rw [e] at eq; cases eq; exact pay _ tail p

private theorem sendCover (q : Fin d) {k : Code d S} {b} (h : Covers [.code k] b) :
    Covers [.code (.send q k)] (fun p => b p + unit q p) := by
  intro _ ex p; cases ex with
  | stop => exact Nat.zero_le _
  | inspect eq | tau eq | test eq => simp [bstep,BStep.sendAt] at eq
  | send eq tail => simp [bstep,BStep.sendAt] at eq; obtain ⟨rfl,rfl,rfl⟩ := eq; exact Nat.add_le_add_right (h _ tail p) _

private theorem blockCover {st : Stack d S} {b} (h : ∀ ctx, ∃ (g : Guard d) (f : Fin d → Ctx d S × Stack d S), bstep ctx st = .block g f ∧
    (∀ q ∈ g.ports, 0 < b q) ∧ ∀ q ∈ g.ports, ∃ left, Covers (f q).2 left ∧ ∀ p, b p = left p + (if g.take then unit q p else 0)) : Covers st b := by
  intro _ ex p; cases ex with
  | stop => exact Nat.zero_le _
  | @tau _ ctx _ _ _ eq _ | @send _ ctx _ _ _ _ eq _ => obtain ⟨_,_,e,_⟩ := h ctx; rw [e] at eq; contradiction
  | @inspect _ ctx _ _ q eq mem =>
    obtain ⟨_,_,e,pos,_⟩ := h ctx; rw [e] at eq; cases eq; by_cases he : p=q
    · subst p; simp [unit]; exact Nat.succ_le_of_lt (pos q mem)
    · simp [unit,he]
  | @test _ ctx _ _ q _ eq mem tail =>
    obtain ⟨_,_,e,_,pay⟩ := h ctx; rw [e] at eq; cases eq; obtain ⟨left,ok,hp⟩ := pay q mem
    rw [hp]; exact Nat.add_le_add_right (ok _ tail p) _

private theorem fwdCover (i j : Fin d) {k : Code d S} (m : ℕ) (pay : Covers [.code k] (bump i j m)) :
    Covers [.code (.consumeAt {i,j} fun s => .send (if s = i then j else i) k)] (bump i j (m+1)) := by
  apply blockCover; intro ctx; refine ⟨_,_,rfl,?_,?_⟩
  · intro q mem; change q ∈ ({i,j} : Finset _) at mem
    rcases Finset.mem_insert.mp mem with e|e <;> simp_all [bump,unit]
  · intro q mem; change q ∈ ({i,j} : Finset _) at mem
    refine ⟨_,sendCover _ pay,?_⟩; intro p; simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with mem|mem <;> subst q <;> by_cases eq : i=j <;> by_cases hi : p=i <;> by_cases hj : p=j <;> simp_all [bump,unit,eq_comm] <;> omega

theorem coverRole (a : Fin d × Fin d) (i j : Fin d) (ne : i ≠ j) (role : ORRole) :
    Covers [.code (.orCall role i j (fun o => .set (setOut a o) .done))] (bump i j 2) := by
  have nilCover : Covers ([] : Stack d (Store d)) (fun _ => 0) := by intro _ ex p; cases ex <;> simp_all [bstep]
  have ret (o : OrOut) : Covers (d := d) [.code (.set (setOut a o) .done)] (fun _ => 0) :=
    pureCover fun _ => ⟨_,_,rfl,pureCover fun _ => ⟨_,_,rfl,nilCover⟩⟩
  apply pureCover; intro ctx; refine ⟨_,_,rfl,?_⟩
  convert coversCall i j _ [] ne role ret using 1
  funext p; by_cases hi : p=i <;> by_cases hj : p=j <;> simp [bump,unit,hi,hj]

private abbrev callCover (a : Fin d × Fin d) (i j : Fin d) (ne : i ≠ j) (bit : Bool) := coverRole a i j ne (.participant bit)

theorem relayCovers (i j : Fin d) (ne : i ≠ j) :
    Covers [.code (relayBranch (i,j))] (fun p => (if p=i then 4 else 0) + (if p=j then 4 else 0)) := by
  suffices h : Covers [.code (relayBranch (i,j))] (bump i j 4) by
    convert h using 1; funext p; by_cases hi : p=i <;> by_cases hj : p=j <;> simp [bump,unit,hi,hj]
  unfold relayBranch; apply fwdCover i j 3; apply fwdCover i j 2
  apply pureCover; intro ctx; refine ⟨_,_,rfl,?_⟩; dsimp only; split
  · apply pureCover; intro v; refine ⟨_,_,rfl,?_⟩; rw [bumpSwap i j]; exact callCover _ _ _ ne.symm _
  · apply pureCover; intro v; refine ⟨_,_,rfl,?_⟩
    apply blockCover; intro w; refine ⟨_,_,rfl,?_,?_⟩
    · intro q mem; change q ∈ ({i,j} : Finset _) at mem; rcases Finset.mem_insert.mp mem with e|e <;> simp_all [bump,unit]
    · intro q _; refine ⟨bump i j 2,?_,by simp⟩
      apply pureCover; intro u; refine ⟨_,_,rfl,?_⟩; split <;> simp [ne,ne.symm] <;> first | exact callCover _ _ _ ne _ | (rw [bumpSwap i j]; exact callCover _ _ _ ne.symm _)

end EulerianLE.RelayBranchBudget

namespace EulerianLE.RelayPeek
open BranchProgress ObservationDrain
variable {d : ℕ} {S : Type}

def Pledge (g : Guard d) (f : Fin d → Ctx d S × Stack d S) := ∀ (Q : Fin d → ℕ) p, g.select Q = some p →
  g.take = false → ∃ n, Claim Q p n (f p).2

inductive Well : Stack d S → Prop where
  | mk {st} (peek : ∀ ctx g f, bstep ctx st = .block g f → Pledge g f)
       (tau : ∀ ctx c t, bstep ctx st = .tau c t → Well t)
       (send : ∀ ctx i c t, bstep ctx st = .send i c t → Well t)
       (test : ∀ ctx g f, bstep ctx st = .block g f → ∀ p ∈ g.ports, Well (f p).2) : Well st

private def Next : BStep d S → Prop
  | .tau _ t | .send _ _ t => Well t
  | .block g f => Pledge g f ∧ ∀ p ∈ g.ports, Well (f p).2
  | _ => True

theorem make {st : Stack d S} (h : ∀ ctx, Next (bstep ctx st)) : Well st := by
  constructor
  · intro ctx g f he; have hh := h ctx; rw [he] at hh; exact hh.1
  · intro ctx c t he; have hh := h ctx; rw [he] at hh; exact hh
  · intro ctx i c t he; have hh := h ctx; rw [he] at hh; exact hh
  · intro ctx g f he; have hh := h ctx; rw [he] at hh; exact hh.2

private theorem selectedOK {g : Guard d} {Q : Fin d → ℕ} {p} (h : g.select Q = some p) : p ∈ g.ports ∧ max g.need 1 ≤ Q p := by
  have ok := List.find?_some h; simpa only [Bool.and_eq_true,decide_eq_true_eq] using ok

private theorem singleton {p : Fin d} (Q : Fin d → ℕ) (pos : 1 ≤ Q p) : (Guard.mk 1 {p} true).select Q = some p := by
  unfold Guard.select
  have mem := List.mem_finRange p
  cases h : (List.finRange d).find? (fun q => decide (q ∈ ({p} : Finset _)) && decide (max 1 1 ≤ Q q)) with
  | none => have contra := List.find?_eq_none.mp h p mem; simp [pos] at contra
  | some q => have ok := List.find?_some h; simp at ok; rw [ok.1]

private theorem orPledge (i j : Fin d) (l : ORLine d) (k : OrOut → Code d S) (rest : Stack d S) (ctx : Ctx d S)
    {g f} (he : orStep ctx ⟨i,j,l⟩ k rest = .block g f) : Pledge g f := by
  intro Q p sel ht; obtain ⟨mem,len⟩ := selectedOK sel
  refine ⟨1,?_⟩; intro w r _ keep
  obtain ⟨_,next,h⟩ := ChunkORBudget.takeAfterPeek i j k rest ctx w l he ht p mem
  rw [h]; exact ⟨singleton r (by omega),Or.inl rfl⟩

theorem orWell (i j : Fin d) (k : OrOut → Code d S) (rest : Stack d S)
    (ret : ∀ o, Well (.code (k o)::rest)) (l : ORLine d) : Well (.orf ⟨i,j,l⟩ k :: rest) := by
  have down (m : ORLine d) (lt : depth m < depth l) := orWell i j k rest ret m
  apply make; intro ctx; have pledge := @orPledge d S i j l k rest ctx; cases l with
  | ret o => exact ret o
  | i3 | i7 | i12 | f1s | f2s | p11s | p12s => apply down; simp [depth]
  | i4 | i6 | i8 | i11 | i13 | p3 | f1 | f2 | p11 | p12 =>
    constructor
    · exact pledge rfl
    · intro p hp; dsimp [bstep,orStep,BStep.takeAt]; try split_ifs
      all_goals apply down; simp [depth]
termination_by depth l

private def call (a : Fin d × Fin d) (i j : Fin d) (bit : Bool) : Code d (Store d) :=
  .orCall (.participant bit) i j fun o => .set (setOut a o) .done
private theorem callWell (a : Fin d × Fin d) (i j : Fin d) (bit : Bool) : Well [.code (call a i j bit)] := by
  apply make; intro ctx; apply orWell; intro o; apply make; intro w; apply make; intro u; apply make; intro _; trivial

private theorem callClaim (a : Fin d × Fin d) (i j p : Fin d) (bit : Bool) (Q : Fin d → ℕ)
    (sel : (Guard.mk 1 {i,j} false).select Q = some p) : Claim Q p 3 [.code (call a i j bit)] := by
  intro ctx r le eq w t le' eq'; have h := selectShrink sel (fun x => (le' x).trans (le x)) (eq'.trans eq)
  refine ⟨h,Or.inr ?_⟩
  intro u next _ keep
  obtain ⟨_,_,hh⟩ := ChunkORBudget.takeAfterPeek i j (fun o => .set (setOut a o) .done) [] w u (.p3 bit) rfl rfl p (selectedOK h).1
  rw [hh]; exact ⟨singleton next (by have := (selectedOK h).2; omega),Or.inl rfl⟩

private theorem forward (i j : Fin d) {k : Code d S} (ok : Well [.code k]) :
    Well [.code (.consumeAt {i,j} fun s => .send (if s=i then j else i) k)] := by
  apply make; intro ctx; constructor
  · intro _ _ _ h; contradiction
  · intro q _; apply make; intro _; exact ok

theorem relayWell (a : Fin d × Fin d) : Well [.code (relayBranch a)] := by
  obtain ⟨i,j⟩ := a; unfold relayBranch; apply forward; apply forward; apply make; intro ctx
  dsimp [bstep,Next]; split
  · apply make; intro _; exact callWell _ _ _ _
  · apply make; intro _; apply make; intro _; constructor
    · intro Q p sel _; refine ⟨4,?_⟩; intro w r le eq
      apply callClaim; have sel' := selectShrink sel le eq
      by_cases a : ctx.sig i = 2 <;> by_cases b : i=j <;> simp_all [Finset.pair_comm]
    · intro p _; apply make; intro _; exact callWell _ _ _ _

end EulerianLE.RelayPeek

namespace EulerianLE.RelayLedger
open ChunkORBudget ChunkParallel
variable {d : ℕ}
private abbrev Stk (d : ℕ) := List (Frame d (Store d))
def due (a : Fin d × Fin d) (p : Fin d) := (if p = a.1 then 4 else 0) + (if p = a.2 then 4 else 0)
structure Cell (a : Fin d × Fin d) (st : Stk d) (used : Fin d → ℕ) (sent : ℕ) : Prop where
  exactPay : ∀ rem n, Executes st rem n → (∀ p, used p + rem p = due a p) ∧ sent + n = 4
  safe : ∀ charge, Demand st charge → ∀ p, used p + charge p ≤ due a p
  well : RelayPeek.Well st

inductive Book : Pairs d → List (Stk d) → (Fin d → ℕ) → ℕ → Prop where
  | nil : Book [] [] (fun _ => 0) 0
  | cons {a as st bs u v m n} (cell : Cell a st u m) (tail : Book as bs v n) :
      Book (a :: as) (st :: bs) (fun p => u p + v p) (m+n)

private theorem startBook (as : Pairs d) (dis : ∀ a ∈ as, a.1 ≠ a.2) :
    Book as ((as.map relayBranch).map fun c => [.code c]) (fun _ => 0) 0 := by
  induction as with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨i,j⟩ := a
    have h := RelayBranchBudget.relayPays i j (dis (i,j) List.mem_cons_self)
    have cell : Cell (i,j) [.code (relayBranch (i,j))] (fun _ => 0) 0 := by
      constructor
      · intro rem n ex; obtain ⟨rfl,rfl⟩ := h _ _ ex; simp [due]
      · simpa [due,Covers] using RelayBranchBudget.relayCovers i j (dis (i,j) List.mem_cons_self)
      · exact RelayPeek.relayWell _
    exact Book.cons cell (ih fun a ha => dis _ (List.mem_cons_of_mem _ ha))

theorem updateBook {as bs u n} (h : Book as bs u n) {j : ℕ} {st st' : Stk d} (sel : bs[j]? = some st)
    (chg : Fin d → ℕ) (delta : ℕ)
    (move : ∀ a v m, Cell a st v m → Cell a st' (fun p => v p + chg p) (m+delta)) :
    Book as (bs.set j st') (fun p => u p + chg p) (n+delta) := by
  induction h generalizing j with
  | nil => simp at sel
  | @cons a as s bs v w m n ok tl ih =>
    cases j with
    | zero => simp at sel; subst s
              convert Book.cons (move a v m ok) tl using 1 <;> first | (funext p; dsimp; omega) | omega | rfl
    | succ j => simpa [Nat.add_assoc] using Book.cons ok (ih sel)

theorem noAbort {as : Pairs d} {bs u n} (h : Book as bs u n) {j : ℕ} {ctx} (sel : Pick ctx bs j .halt) : False := by
  obtain ⟨st,hst,eq⟩ := sel
  induction h generalizing j with
  | nil => simp at hst
  | cons ok _ ih => cases j with
    | zero => simp at hst; subst st; have bad := (ok.exactPay (fun _ => 0) 5 (.abort eq)).2; omega
    | succ j => exact ih hst

theorem whole {as : Pairs d} {bs u n} (h : Book as bs u n) (empty : ∀ st ∈ bs, st = []) :
    n = 4*as.length ∧ ∀ p, u p = 4*((as.flatMap fun a => [a.1,a.2]).count p) := by
  induction h with
  | nil => simp
  | @cons a as st bs u v m n ok _ ih =>
    obtain rfl := empty st List.mem_cons_self
    have ex : Executes ([] : Stk d) (fun _ => 0) 0 := .done (ctx := ⟨Store.fresh (.none,[]),fun _ => 0,fun _ => 0⟩) rfl
    obtain ⟨hu,hm⟩ := ok.exactPay _ _ ex; obtain ⟨hn,hv⟩ := ih (fun st hs => empty st (List.mem_cons_of_mem _ hs))
    constructor
    · simp_all; omega
    · intro p; specialize hu p; change u p + v p = _; rw [hv]; by_cases hi : p = a.1 <;> by_cases hj : p = a.2 <;> simp_all [due,eq_comm] <;> omega

private def Glob (as : Pairs d) (bs : List (Stk d)) {P : NodeProg d (ChunkIO d)} (c : LConfig P) :=
  Book as bs (fun p => c.sent p + c.consumed p) (∑ p, c.sent p)

private def Out (ctx : Ctx d (Store d)) := (ctx.store.result,ctx.store.pi)
private abbrev Prog (x : ChunkIO d) := chunkProg d .relay x
private def Final {x : ChunkIO d} (c : LConfig (Prog x)) :=
  (∑ p, c.sent p) = 4*x.2.length ∧ ∀ p, c.sent p + c.consumed p = 4*((x.2.flatMap fun a => [a.1,a.2]).count p)

private theorem finishStep {x : ChunkIO d} {c z : LConfig (Prog x)} {ctx main bs}
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (book : Glob x.2 bs c) (op : c.opStep = some z) :
    (∃ ctx', z.status = .running ⟨ctx',main,none⟩ ∧ Final z) ∨
    ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Glob x.2 bs' z := by
  let st : (Prog x).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs Out ((Prog x).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at op; generalize hi : (Prog x).step st = instr at ins op
  cases ins with
  | join empty => cases Option.some.inj op; exact Or.inl ⟨_,rfl,whole book empty⟩
  | halt _ pick => exact (noAbort book pick).elim
  | tau j c' s pick =>
    obtain ⟨st,hst,eq⟩ := pick; cases Option.some.inj op
    have h := updateBook book hst (st' := s) (fun _ => 0) 0 (fun a v m ok => ⟨fun _ _ ex => by simpa using ok.exactPay _ _ (.tau eq ex),fun _ ex p => by simpa using ok.safe _ (.tau eq ex) p,by obtain ⟨_,ht,_,_⟩ := ok.well; exact ht _ _ _ eq⟩)
    exact Or.inr ⟨_,_,rfl,by simpa [Glob] using h⟩
  | send j i c' s pick =>
    obtain ⟨st,hst,eq⟩ := pick; cases Option.some.inj op
    have h := updateBook book hst (st' := s) (unit i) 1 (fun a v m ok => by
      constructor
      · intro b n ex; obtain ⟨hp,hn⟩ := ok.exactPay _ _ (.send eq ex); exact ⟨fun p => by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hp p,by omega⟩
      · intro b ex p; simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ok.safe _ (.send eq ex) p
      · obtain ⟨_,_,ht,_⟩ := ok.well; exact ht _ _ _ _ eq)
    right; refine ⟨_,_,rfl,?_⟩; unfold Glob; dsimp only
    convert h using 1
    · funext p; by_cases he : p=i <;> simp [Function.update,unit,he] <;> omega
    · rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.sum_erase_add _ c.sent (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]; omega
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨n,g,p⟩ := triple; obtain ⟨mem,j,f,⟨st,hs',eq⟩,hsc⟩ := win _ _ _ _ hf
      let chg := fun q => if g.take then unit p q else 0
      have h := updateBook book hs' (st' := (f p).2) chg 0 (fun a v m ok => by
        constructor
        · intro b n ex; obtain ⟨hp,hn⟩ := ok.exactPay _ _ (.test eq mem ex); exact ⟨fun q => by simpa [chg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hp q,by omega⟩
        · intro b ex q; simpa [chg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok.safe _ (.test eq mem ex) q
        · obtain ⟨_,_,_,ht⟩ := ok.well; exact ht _ _ _ eq p mem)
      cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;> right <;> refine ⟨_,_,rfl,?_⟩
      · simpa [Glob,chg,ht] using h
      · simp only [Nat.add_zero] at h; unfold Glob; dsimp only; convert h using 1; funext q; by_cases he : q=p <;> simp [Function.update,chg,unit,ht,he] <;> omega

private abbrev CodeT (d : ℕ) := Code d (Store d)
private def setResult (s : Store d) := {s with result := .nonLeader}
private def decideEnd : CodeT d := .get fun ctx => if ctx.store.term then .set setResult .halt else .done
private def afterJoin : CodeT d := .set afterRelay decideEnd
private def makeBranches : CodeT d := .get fun ctx => .par (ctx.store.pi.map relayBranch) afterJoin
private def freshCtx (x : ChunkIO d) : Ctx d (Store d) := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
private def Zero {x : ChunkIO d} (c : LConfig (Prog x)) := ∀ p, c.sent p = 0 ∧ c.consumed p = 0

private inductive After : Stk d → Prop where
  | join : After [.code afterJoin]
  | decide : After [.code decideEnd]
  | set : After [.code (.set setResult .halt)]
  | halt : After [.code .halt]
  | done : After [.code .done]
  | empty : After []

private inductive Shape (x : ChunkIO d) (c : LConfig (Prog x)) : Prop where
  | asleep (hs : c.status = .asleep) (zero : Zero c)
  | start (hs : c.status = .running (Prog x).init) (zero : Zero c)
  | reset (hs : c.status = .running ⟨freshCtx x,[.code (.resetCounters makeBranches)],none⟩) (zero : Zero c)
  | get (hs : c.status = .running ⟨freshCtx x,[.code makeBranches],none⟩) (zero : Zero c)
  | fork (hs : c.status = .running ⟨freshCtx x,[.code (.par (x.2.map relayBranch) afterJoin)],none⟩) (zero : Zero c)
  | par (ctx bs) (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩) (book : Glob x.2 bs c) (fuel : ∃ n, BranchProgress.Capacity bs n)
  | after (ctx stk) (hs : c.status = .running ⟨ctx,stk,none⟩) (code : After stk) (fin : Final c)
  | completed (o) (hs : c.status = .completed o) (fin : Final c)

private theorem distinct {as : Pairs d} (hp : IsPairing as) : ∀ a ∈ as, a.1 ≠ a.2 := by
  have nd : (as.flatMap fun a => [a.1,a.2]).Nodup := hp.nodup_iff.mpr (List.nodup_finRange _)
  intro a ha; have := List.nodup_flatMap.mp nd |>.1 a ha; simpa using this

private theorem stable {x : ChunkIO d} (hp : IsPairing x.2) {c z : LConfig (Prog x)} (inv : Shape x c)
    (st : LStep _ c z) : Shape x z := by
  cases st with
  | wake hw => cases inv with
    | asleep _ zero => exact .start rfl zero
    | _ => simp_all
  | deliver i _ => cases inv with
    | asleep hs zero => exact .asleep hs zero
    | start hs zero => exact .start hs zero
    | reset hs zero => exact .reset hs zero
    | get hs zero => exact .get hs zero
    | fork hs zero => exact .fork hs zero
    | par ctx bs hs book fuel => exact .par ctx bs hs book fuel
    | after ctx stk hs code fin => exact .after ctx stk hs code fin
    | completed o hs fin => exact .completed o hs fin
  | op _ op => cases inv with
    | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
    | start hs zero | reset hs zero | get hs zero =>
      rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
      first | exact .reset rfl zero | exact .get rfl zero | exact .fork rfl zero
    | fork hs zero =>
      rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
      refine Shape.par _ _ rfl ?_ ⟨_,BranchProgress.initial _⟩; unfold Glob; dsimp only
      have hs0 p := (zero p).1; have hc0 p := (zero p).2
      simpa [hs0,hc0] using startBook x.2 (distinct hp)
    | par ctx bs hs book fuel =>
      rcases finishStep hs book op with ⟨ctx',hs',fin⟩|⟨ctx',bs',hs',book'⟩
      · exact .after ctx' _ hs' .join fin
      · obtain ⟨n,hn⟩ := fuel
        refine .par ctx' bs' hs' book' ?_
        rcases BranchProgress.advance (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) hn hs op with h|⟨m,_,w,b,h,hm⟩
        · rw [hs'] at h; cases h
        · rw [hs'] at h; cases h; exact ⟨m,hm⟩
    | after ctx stk hs code fin =>
      cases code with
      | decide =>
        rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
        refine Shape.after _ _ rfl ?_ ?_
        · cases ht : ctx.store.term <;> simp [decideEnd,ht] <;> first | exact .set | exact .done
        · exact fin
      | join | set | done | halt | empty =>
        rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
        first | exact .after _ _ rfl .decide fin | exact .after _ _ rfl .halt fin | exact .after _ _ rfl .empty fin | exact .completed _ rfl fin

private theorem invariant {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} (hr : LReach _ c) : Shape x c := by
    induction hr with
    | refl => exact .asleep rfl (fun _ => ⟨rfl,rfl⟩)
    | tail _ st ih => exact stable hp ih st
private theorem finished {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} (hr : LReach _ c)
    (done : c.status.isDone = true) : Final c := by
  cases invariant hp hr with
  | completed _ _ fin => exact fin
  | _ => simp_all [Status.isDone]

/-- Every completed Relay node used four operations at each port and sent four
pulses per input pair. Orientations and simultaneous arrivals need not be fixed. -/
theorem completed {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (chunkProg d .relay x)}
    (hr : LReach _ c) (done : c.status.isDone = true) : (∑ p, c.sent p) = 4*x.2.length ∧
    ∀ p, c.sent p + c.consumed p = 4 := by
  obtain ⟨hs,hu⟩ := finished hp hr done
  exact ⟨hs,fun p => by rw [hu,hp.count_eq p,List.count_finRange]⟩

theorem localCond1 (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond1 (chunkProg d .relay x) := by
  intro c hr hd; obtain ⟨hs,hu⟩ := completed hp hr hd
  have len (as : Pairs d) : (as.flatMap fun a => [a.1,a.2]).length = 2*as.length := by
    induction as with | nil => rfl | cons a as ih => simp [ih]; omega
  have hdg := hp.length_eq; rw [len,List.length_finRange] at hdg
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ => hu p
  simp [Finset.sum_add_distrib] at total; omega

private def CanFinish {x : ChunkIO d} (c : LConfig (Prog x)) :=
  ∃ z, Relation.ReflTransGen (LStep _) c z ∧ z.status.isDone = true

private theorem firstOp {x : ChunkIO d} {c z : LConfig (Prog x)} (op : c.opStep = some z) (rest : CanFinish z) : CanFinish c := by
  obtain ⟨y,m,ok⟩ := rest; exact ⟨y,m.head (.op _ _ op),ok⟩

private theorem goTau {x : ChunkIO d} {st st' : (Prog x).State} {c : LConfig (Prog x)}
    (hs : c.status = .running st) (step : (Prog x).step st = .tau st')
    (rest : ∀ a : LConfig (Prog x), a.status = .running st' → CanFinish a) : CanFinish c := by
  apply firstOp (z := {c with status := .running st'}) _ (rest _ rfl); simp [LConfig.opStep,hs,step]

private theorem goComplete {x : ChunkIO d} {st : (Prog x).State} {c : LConfig (Prog x)} {o}
    (hs : c.status = .running st) (step : (Prog x).step st = .complete o) : CanFinish c := by
  apply firstOp (z := {c with status := .completed o}) _ ⟨_,.refl,rfl⟩; simp [LConfig.opStep,hs,step]

private theorem afterFinish {x : ChunkIO d} {c : LConfig (Prog x)} {ctx stk}
    (hs : c.status = .running ⟨ctx,stk,none⟩) (endCode : After stk) : CanFinish c := by
  have simple {t : Ctx d (Store d)} {a : LConfig (Prog x)} {ss : Stk d}
      (state : a.status = .running ⟨t,ss,none⟩) (shape : ss = [.code .halt] ∨ ss = [.code .done] ∨ ss = []) : CanFinish a := by
    rcases shape with rfl|rfl|rfl
    · exact goComplete state rfl
    · apply goTau state rfl; intro z hz; exact goComplete hz rfl
    · exact goComplete state rfl
  have setEnd {t} {a : LConfig (Prog x)} (state : a.status = .running ⟨t,[.code (.set setResult .halt)],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact simple hz (Or.inl rfl)
  have decEnd {t} {a : LConfig (Prog x)} (state : a.status = .running ⟨t,[.code decideEnd],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz
    change z.status = .running ⟨t,[.code (if t.store.term then .set setResult .halt else .done)],none⟩ at hz
    cases ht : t.store.term <;> simp only [ht,Bool.false_eq_true,↓reduceIte] at hz
    · exact simple hz (Or.inr (Or.inl rfl))
    · exact setEnd hz
  cases endCode with
  | join => apply goTau hs rfl; intro z hz; exact decEnd hz
  | decide => exact decEnd hs
  | set => exact setEnd hs
  | halt => exact simple hs (Or.inl rfl)
  | done => exact simple hs (Or.inr (Or.inl rfl))
  | empty => exact simple hs (Or.inr (Or.inr rfl))

private theorem parFinish {x : ChunkIO d} {c : LConfig (Prog x)} {ctx bs n} (cap : BranchProgress.Capacity bs n)
    (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩) : CanFinish c := by
  obtain ⟨z,w,path,hz⟩ := BranchProgress.canJoin (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) cap hs
  obtain ⟨y,tail,done⟩ := afterFinish (x := x) hz .join; exact ⟨y,path.trans tail,done⟩

/-- Existence of a local continuation to completion, even when other branches
have changed the shared store. No fairness premise is used. -/
theorem canFinish {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} (hr : LReach _ c) :
    ∃ z, Relation.ReflTransGen (LStep _) c z ∧ z.status.isDone = true := by
  have forkEnd {a : LConfig (Prog x)} (state : a.status = .running ⟨freshCtx x,[.code (.par (x.2.map relayBranch) afterJoin)],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact parFinish (BranchProgress.initial _) hz
  have getEnd {a : LConfig (Prog x)} (state : a.status = .running ⟨freshCtx x,[.code makeBranches],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact forkEnd hz
  have resetEnd {a : LConfig (Prog x)} (state : a.status = .running ⟨freshCtx x,[.code (.resetCounters makeBranches)],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact getEnd hz
  have startEnd {a : LConfig (Prog x)} (state : a.status = .running (Prog x).init) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact resetEnd hz
  cases invariant hp hr with
  | asleep hs _ => obtain ⟨y,path,done⟩ := startEnd (a := {c with status := .running (Prog x).init}) rfl; exact ⟨y,path.head (.wake _ hs),done⟩
  | start hs _ => exact startEnd hs
  | reset hs _ => exact resetEnd hs
  | get hs _ => exact getEnd hs
  | fork hs _ => exact forkEnd hs
  | par ctx bs hs _ fuel => obtain ⟨_,cap⟩ := fuel; exact parFinish cap hs
  | after ctx stk hs code _ => exact afterFinish hs code
  | completed o hs _ => exact ⟨c,.refl,by simp [hs,Status.isDone]⟩

theorem terminatedSpent {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} (hr : LReach _ c) (i : Fin d)
    (ht : PortTerminated _ c i) : c.sent i + c.consumed i = 4 := by
  obtain ⟨z,path,done⟩ := canFinish hp hr
  have final := (completed hp (hr.trans path) done).2 i
  suffices z.sent i + z.consumed i = c.sent i + c.consumed i by omega
  clear done final; induction path with
  | refl => rfl
  | tail before step ih =>
    cases step with
    | wake | deliver => exact ih
    | op _ op => rcases localOpCount op i with eq|⟨_,touch⟩; exact eq.trans ih; exact (ht _ before _ op touch).elim

def ceiling (as : Pairs d) (p : Fin d) := 4*((as.flatMap fun a => [a.1,a.2]).count p)
private theorem ceilingCons (a : Fin d × Fin d) (as : Pairs d) (p : Fin d) : ceiling (a::as) p = due a p + ceiling as p := by
  by_cases hi : p=a.1 <;> by_cases hj : p=a.2 <;> simp_all [ceiling,due,List.count_cons,eq_comm] <;> omega

private theorem usedLe {as : Pairs d} {bs u n} (book : Book as bs u n) (p : Fin d) : u p ≤ ceiling as p := by
  induction book with
  | nil => simp [ceiling]
  | cons cell _ ih => have := cell.safe _ .stop p; rw [ceilingCons]; dsimp only at *; omega

theorem reserve {as : Pairs d} {bs u n} {j : ℕ} {st : Stk d} (book : Book as bs u n) (sel : bs[j]? = some st)
    (p : Fin d) (req : Demand st (unit p)) : u p < ceiling as p := by
  induction book generalizing j with
  | nil => simp at sel
  | @cons a as s bs v w m n ok tail ih =>
    rw [ceilingCons]; change v p + w p < _
    cases j with
    | zero => simp at sel; subst s; have h := ok.safe _ req p; simp [unit] at h; have := usedLe tail p; omega
    | succ j => have h := ih sel; have hu := ok.safe _ .stop p; change v p + 0 ≤ due a p at hu; omega

private theorem parTouch {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} {ctx main bs}
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (book : Glob x.2 bs c) {p} (touch : c.Touches p) : c.sent p + c.consumed p < 4 := by
  let st : (Prog x).State := ⟨ctx,main,some bs⟩; change c.status = .running st at hs
  have ins : Dispatch ctx main bs Out ((Prog x).step st) := dispatch ..
  simp only [LConfig.Touches,hs] at touch
  generalize hi : (Prog x).step st = instr at ins touch
  have cap : ceiling x.2 p = 4 := by rw [ceiling,hp.count_eq p,List.count_finRange]
  rw [← cap]; cases ins with
  | join | halt | tau => exact touch.elim
  | send j q w s pick => obtain rfl : q = p := touch; obtain ⟨_,sel,h⟩ := pick; apply reserve book sel
                         simpa using Demand.send h (.stop : Demand s (fun _ => 0))
  | test gs sc guards _ => obtain ⟨g,mem,hp'⟩ := touch; obtain ⟨_,_,_,sel,h⟩ := guards g mem; exact reserve book sel p (.inspect h hp')

theorem localCond2 (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond2 (Prog x) 4 := by
  intro c hr p; refine ⟨terminatedSpent hp hr p,?_⟩; intro full z path y opY touch
  have bound : z.sent p + z.consumed p < 4 := by
    cases invariant hp (hr.trans path) with
    | par ctx bs hs book _ => exact parTouch hp hs book touch
    | asleep hs _ | completed _ hs _ => simp [LConfig.Touches,hs] at touch
    | start hs _ | reset hs _ | get hs _ | fork hs _ => rw [LConfig.Touches,hs] at touch; exact touch.elim
    | after ctx stk hs after _ => rw [LConfig.Touches,hs] at touch; cases after <;> exact touch.elim
  have mono : c.sent p + c.consumed p ≤ z.sent p + z.consumed p := by
    clear touch bound opY; induction path with
    | refl => rfl
    | tail _ st ih => cases st with
      | wake | deliver => exact ih
      | op _ op => rcases localOpCount op p with eq|⟨eq,_⟩ <;> omega
  omega

theorem bookWell {as : Pairs d} {bs u n} (book : Book as bs u n) {j : ℕ} {s : Stk d}
    (sel : bs[j]? = some s) : RelayPeek.Well s := by
  induction book generalizing j with
  | nil => simp at sel
  | cons ok _ ih => cases j with
    | zero => simp at sel; subst s; exact ok.well
    | succ j => exact ih sel

private theorem parDrain {x : ChunkIO d} {c z : LConfig (Prog x)} {ctx bs N} (cap : BranchProgress.Capacity bs N)
    (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩) (book : Glob x.2 bs c) (op : c.opStep = some z)
    (i : Fin d) (fresh : c.obs i < z.obs i) : ObservationDrain.Payable z i (z.obs i) := by
  let main : Stk d := [.code afterJoin]
  let st : (Prog x).State := ⟨ctx,main,some bs⟩; change c.status = .running st at hs
  have adv := BranchProgress.advance (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) cap hs op
  have ins : Dispatch ctx main bs Out ((Prog x).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at op; generalize hi : (Prog x).step st = instr at ins op
  cases ins with
  | join | tau | send | halt => cases Option.some.inj op; exact (Nat.lt_irrefl _ fresh).elim
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨n,g,p⟩ := triple; obtain ⟨mem,j,f,pick,st'⟩ := win _ _ _ _ hf
      have need := (BranchProgress.guardInfo cap pick).1; obtain ⟨s,sel,h⟩ := pick
      have eqMax : max g.need 1 = 1 := max_eq_right need
      cases ht : g.take with
      | true =>
        simp [hf,ht,st'] at op; subst z; refine ⟨_,.refl,?_⟩
        by_cases he : i=p <;> simp_all [Function.update] <;> omega
      | false =>
        simp [hf,ht,st'] at op; subst z
        by_cases he : i=p
        · subst i; obtain ⟨peek,_,_,_⟩ := bookWell book sel
          obtain ⟨m,claim⟩ := peek _ _ _ h c.queue p (ObservationDrain.selected hf) ht
          have pend : ObservationDrain.Pending (bs.set j (f p).2) c.queue p := ⟨j,_,m,by simp [List.getElem?_eq_some_iff.mp sel |>.choose],claim⟩
          rcases adv with join|⟨M,_,w,b,e,cm⟩
          · cases join
          · cases e
            dsimp only at fresh ⊢; simp only [Function.update_self,eqMax] at fresh ⊢
            rw [max_eq_right (by omega : c.obs p ≤ c.consumed p+1)]
            apply ObservationDrain.payPending (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) cm _ rfl
            exact pend
        · simp [Function.update,he] at fresh

theorem localCond3 (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond3 (Prog x) := by
  apply ObservationDrain.ofNew; intro c z hr op i fresh
  cases invariant hp hr with
  | par ctx bs hs book fuel => obtain ⟨_,cap⟩ := fuel; exact parDrain cap hs book op i fresh
  | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
  | start hs _ | reset hs _ | get hs _ | fork hs _ =>
    rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op; exact (Nat.lt_irrefl _ fresh).elim
  | after ctx stk hs code _ => cases code <;> rw [LConfig.opStep,hs] at op <;> change some _ = some z at op <;> cases Option.some.inj op <;> exact (Nat.lt_irrefl _ fresh).elim

theorem conditions (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond1 (Prog x) ∧ LocalCond2 (Prog x) 4 ∧ LocalCond3 (Prog x) :=
  ⟨localCond1 x hp,localCond2 x hp,localCond3 x hp⟩

end EulerianLE.RelayLedger

namespace EulerianLE.CheckParallel
open ChunkORBudget RelayLedger ChunkParallel BranchProgress LocalCertificate
variable {d : ℕ} {O : Type} {code : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O}

private def Account (M : Pairs d) (bs : List (Stack d (Store d))) (σ ρ : Counts d) := Book M bs (fun p => σ p+ρ p) (∑ p, σ p)

private theorem finish {M : Pairs d} {bs σ ρ} (hp : IsPairing M) (book : Account M bs σ ρ) (empty : ∀ st ∈ bs, st = []) :
    (∑ p, σ p = ∑ p, ρ p) ∧ ∀ p, σ p + ρ p = 4 := by
  obtain ⟨s,u⟩ := whole book empty
  have all4 (p : Fin d) : σ p + ρ p = 4 := by simpa [hp.count_eq p] using u p
  have len (as : Pairs d) : (CheckProbe.ends as).length = 2*as.length := by induction as with | nil => rfl | cons a as ih => change (CheckProbe.ends as).length+2 = _; simp [ih]; omega
  have hd := hp.length_eq; change (CheckProbe.ends M).length = _ at hd; rw [len,List.length_finRange] at hd
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ => all4 p; simp [Finset.sum_add_distrib] at total; exact ⟨by omega,all4⟩

private theorem tauBook {M : Pairs d} {bs σ ρ ctx j w t} (book : Account M bs σ ρ) (pick : Pick ctx bs j (.tau w t)) : Account M (bs.set j t) σ ρ := by
  obtain ⟨st,sel,e⟩ := pick
  have h := updateBook book sel (st' := t) (fun _ => 0) 0 (fun a v m ok => ⟨fun _ _ ex => by simpa using ok.exactPay _ _ (.tau e ex),fun _ ex p => by simpa using ok.safe _ (.tau e ex) p,by obtain ⟨_,ht,_,_⟩ := ok.well; exact ht _ _ _ e⟩)
  simpa [Account] using h

private theorem sendBook {M : Pairs d} {bs σ ρ ctx j i w t} (book : Account M bs σ ρ) (pick : Pick ctx bs j (.send i w t)) : Account M (bs.set j t) (inc σ i) ρ := by
  obtain ⟨st,sel,e⟩ := pick
  have h := updateBook book sel (st' := t) (unit i) 1 (fun a v m ok => by
    constructor
    · intro b n ex; obtain ⟨hp,hn⟩ := ok.exactPay _ _ (.send e ex); exact ⟨fun p => by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hp p,by omega⟩
    · intro b ex p; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok.safe _ (.send e ex) p
    · obtain ⟨_,_,kt,_⟩ := ok.well; exact kt _ _ _ _ e)
  unfold Account; convert h using 1
  · funext p; by_cases eq : p=i <;> simp [inc,unit,Function.update,eq] <;> omega
  · change (∑ p, Function.update σ i (σ i+1) p) = _; rw [Finset.sum_update_of_mem (Finset.mem_univ i),← Finset.sum_erase_add _ σ (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]; omega

private theorem testBook {M : Pairs d} {bs σ ρ ctx j g f p} (book : Account M bs σ ρ) (pick : Pick ctx bs j (.block g f)) (mem : p ∈ g.ports) :
    Account M (bs.set j (f p).2) σ (nextCount g ρ p) := by
  obtain ⟨st,sel,e⟩ := pick; let chg := fun q => if g.take then unit p q else 0
  have h := updateBook book sel (st' := (f p).2) chg 0 (fun a v m ok => by
    constructor
    · intro b n ex; obtain ⟨hp,hn⟩ := ok.exactPay _ _ (.test e mem ex); exact ⟨fun q => by simpa [chg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hp q,by omega⟩
    · intro b ex q; simpa [chg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok.safe _ (.test e mem ex) q
    · obtain ⟨_,_,_,kt⟩ := ok.well; exact kt _ _ _ e p mem)
  unfold Account; simp only [Nat.add_zero] at h; convert h using 1; funext q; cases ht : g.take <;> by_cases eq : q=p <;> simp [chg,nextCount,inc,unit,ht,Function.update,eq] <;> omega

theorem certify {M : Pairs d} (hp : IsPairing M) {ctx main bs σ ρ N} (book : Account M bs σ ρ) (cap : Capacity bs N)
    (after : ∀ w s r, (∑ p, s p = ∑ p, r p) → (∀ p, s p+r p=4) → Tree (code.prog s₀ out) 4 ⟨w,main,none⟩ s r) :
    Tree (code.prog s₀ out) 4 ⟨ctx,main,some bs⟩ σ ρ := by
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  generalize hi : (code.prog s₀ out).step st = instr at ins
  have ceiling4 p : ceiling M p = 4 := by rw [ceiling,hp.count_eq p,List.count_finRange]
  cases ins with
  | join empty => obtain ⟨balanced,full⟩ := finish hp book empty; exact .tau hi (after _ _ _ balanced full)
  | halt _ bad => exact (noAbort book bad).elim
  | tau j w t pick => obtain ⟨m,lt,cap'⟩ := tauLess cap pick; exact .tau hi (certify hp (tauBook book pick) cap' after)
  | send j i w t pick =>
    obtain ⟨m,lt,cap'⟩ := sendLess cap pick; apply Tree.send hi _ (certify hp (sendBook book pick) cap' after)
    obtain ⟨s,sel,h⟩ := pick; rw [←ceiling4 i]; exact reserve book sel i (by simpa using Demand.send h (.stop : Demand t (fun _ => 0)))
  | test gs sc guards win =>
    apply Tree.test hi
    · obtain ⟨g,mem,j,f,pick⟩ := waiting ctx main bs out hi; exact ⟨g,mem,(guardInfo cap pick).2⟩
    · intro g mem p hp'; obtain ⟨j,f,s,sel,h⟩ := guards g mem; rw [←ceiling4 p]; exact reserve book sel p (.inspect h hp')
    · intro Q n g p hf; obtain ⟨mem,j,f,pick,e⟩ := win _ _ _ _ hf; obtain ⟨m,lt,cap'⟩ := testLess cap pick mem
      rw [e]; exact certify hp (testBook book pick mem) cap' after
    · intro Q n g p hf z status que; obtain ⟨mem,j,f,pick,e⟩ := win _ _ _ _ hf; obtain ⟨m,_,cap'⟩ := testLess cap pick mem
      have one := max_eq_right (guardInfo cap pick).1; obtain ⟨s,sel,h⟩ := pick
      cases ht : g.take with
      | true => exact ⟨z,.refl,by simp [one,ht]⟩
      | false =>
        obtain ⟨wk,_,_,_⟩ := bookWell book sel; obtain ⟨n,claim⟩ := wk _ _ _ h Q p (ObservationDrain.selected hf) ht
        rw [e] at status; simp only [nextQueue,ht,Bool.false_eq_true,↓reduceIte] at que
        simp only [one,ht,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
        apply ObservationDrain.payPending cap' _ status; rw [que]; exact ⟨j,_,n,by simp [List.getElem?_eq_some_iff.mp sel |>.choose],claim⟩
termination_by N

def branch (a : Fin d × Fin d) (role : ORRole) : Code d (Store d) := .orCall role a.1 a.2 fun o => .set (setOut a o) .done

private theorem branchReady (a : Fin d × Fin d) (role : ORRole) : Bounded 9 [.code (branch a role)] ∧ RelayPeek.Well [.code (branch a role)] := by
  constructor
  · intro ctx; have t := orBound a.1 a.2 (fun o => .set (setOut a o) .done) [] 2 (by intro o c v w; rfl) role.start
    cases role <;> exact t
  · apply RelayPeek.make; intro _; apply RelayPeek.orWell; intro o; apply RelayPeek.make; intro _; apply RelayPeek.make; intro _; apply RelayPeek.make; intro _; trivial

private theorem startCell (a : Fin d × Fin d) (ne : a.1 ≠ a.2) (role : ORRole) :
    Cell a [.code (branch a role)] (RelayBranchBudget.bump a.1 a.2 2) 2 := by
  refine ⟨?_,?_,(branchReady _ _).2⟩
  · intro rem n ex; obtain ⟨rfl,rfl⟩ := RelayBranchBudget.callRole a a.1 a.2 ne role _ _ ex
    exact ⟨fun p => by by_cases i : p=a.1 <;> by_cases j : p=a.2 <;> simp_all [RelayBranchBudget.bump,unit,due,eq_comm],rfl⟩
  · intro rem ex p; have cap := RelayBranchBudget.coverRole a a.1 a.2 ne role _ ex p
    by_cases i : p=a.1 <;> by_cases j : p=a.2 <;> simp_all [RelayBranchBudget.bump,unit,due,eq_comm] <;> omega

private theorem initial (M : Pairs d) (dis : ∀ a ∈ M, a.1 ≠ a.2) (roles : Fin d × Fin d → ORRole) :
    let bs := (M.map fun a => branch a (roles a)).map fun k => [.code k]
    Book M bs (fun p => 2*((CheckProbe.ends M).count p)) (2*M.length) ∧ Capacity bs (9*M.length) := by
  induction M with
  | nil => exact ⟨Book.nil,Capacity.nil⟩
  | cons a M ih =>
    obtain ⟨tail,cap⟩ := ih fun v hv => dis v (List.mem_cons_of_mem _ hv)
    dsimp only; constructor
    · convert Book.cons (startCell a (dis a List.mem_cons_self) (roles a)) tail using 1
      · rfl
      · funext p; by_cases i : p=a.1 <;> by_cases j : p=a.2 <;> simp_all [CheckProbe.ends,RelayBranchBudget.bump,unit,eq_comm] <;> omega
      · simp; omega
    · simpa [Nat.mul_add,Nat.add_comm] using Capacity.cons (branchReady a (roles a)).1 cap

/-- The local-leader path starts global OR with two operations already spent
at every port and balanced total traffic. The inherited *total* number of
sends is two per input pair; no such per-pair claim is needed. -/
theorem globalTree {ctx : Ctx d (Store d)} {k rest} (hp : IsPairing ctx.store.pi)
    (used : ∀ p, ctx.sig p + ctx.rho p = 2) (bal : ∑ p, ctx.sig p = ∑ p, ctx.rho p)
    (after : ∀ w s r, (∑ p, s p = ∑ p, r p) → (∀ p, s p+r p=4) → Tree (code.prog s₀ out) 4 ⟨w,.code (.set (fun t => {t with cgl := allZero t}) k)::rest,none⟩ s r) :
    Tree (code.prog s₀ out) 4 ⟨ctx,.code (cglB k)::rest,none⟩ ctx.sig ctx.rho := by
  let M := ctx.store.pi
  let roles := fun (a : Fin d × Fin d) => if some a.2 = (lexMin M).map (·.2) then ORRole.initiator else ORRole.participant false
  have dis : ∀ a ∈ M, a.1 ≠ a.2 := by
    have nd := hp.nodup_iff.mpr (List.nodup_finRange d); intro a ha; have := List.nodup_flatMap.mp nd |>.1 a ha; simpa using this
  obtain ⟨book,cap⟩ := initial M dis roles
  have len (as : Pairs d) : (CheckProbe.ends as).length = 2*as.length := by induction as with | nil => rfl | cons a as ih => change (CheckProbe.ends as).length+2 = _; simp [ih]; omega
  have hd := hp.length_eq; change (CheckProbe.ends M).length = _ at hd; rw [len,List.length_finRange] at hd
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ => used p; simp [Finset.sum_add_distrib] at total
  apply Tree.tau rfl; apply Tree.tau rfl; apply certify hp _ cap after
  unfold Account; convert book using 1
  · funext p; change ctx.sig p + ctx.rho p = 2*((ctx.store.pi.flatMap fun a => [a.1,a.2]).count p); rw [used,hp.count_eq p,List.count_finRange]
  · omega

end EulerianLE.CheckParallel

namespace EulerianLE.CheckChunk
open CheckInstructions LocalCertificate CheckProbe
variable {d : ℕ} {O : Type} {code : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O}

private theorem recvFold (xs : List (Fin d)) {k rest} {c : Ctx d (Store d)} (full : ∀ p, c.sig p = 2) (bound : ∀ p, c.rho p ≤ 2)
    (outside : ∀ p ∉ xs, c.rho p = 2) (after : ∀ w : Ctx d (Store d), w.store = c.store → (∀ p, w.sig p=2) → (∀ p, w.rho p=2) → At code s₀ out w (.code k::rest)) :
    At code s₀ out c (.code (xs.foldr (fun i k' => .get fun w => .recv i (2-w.rho i) k') k)::rest) := by
  induction xs generalizing c with
  | nil => exact after c rfl full (fun p => outside p (by simp))
  | cons i xs ih =>
    apply Tree.tau rfl; apply recvTree (ctx := c) i (2-c.rho i) (by have := bound i; rw [full]; omega)
    apply ih (c := {c with rho := addN c.rho i (2-c.rho i)}) full
    · intro p; by_cases e : p=i <;> simp [addN,Function.update,e,bound] <;> omega
    · intro p h; by_cases e : p=i
      · subst p; simp [addN]; have := bound i; omega
      · simp [addN,Function.update,e,outside p (by simp [e,h])]
    · exact after

private theorem sendFold (xs : List (Fin d)) {k rest} {c : Ctx d (Store d)} (bound : ∀ p, c.sig p ≤ 2 ∧ c.rho p ≤ 2)
    (outside : ∀ p ∉ xs, c.sig p = 2) (after : ∀ w : Ctx d (Store d), w.store = c.store → (∀ p, w.sig p=2) → w.rho=c.rho → At code s₀ out w (.code k::rest)) :
    At code s₀ out c (.code (xs.foldr (fun i k' => .get fun w => sendN i (2-w.sig i) k') k)::rest) := by
  induction xs generalizing c with
  | nil => exact after c rfl (fun p => outside p (by simp)) rfl
  | cons i xs ih =>
    apply Tree.tau rfl; apply sendTree (ctx := c) i (2-c.sig i) (by obtain ⟨a,b⟩ := bound i; omega)
    apply ih
    · intro p; have h := bound p; by_cases e : p=i
      · subst p; simp [addN]; omega
      · simpa [addN,Function.update,e] using h
    · intro p h; by_cases e : p=i
      · subst p; simp [addN]; have := (bound i).1; omega
      · simp [addN,Function.update,e,outside p (by simp [e,h])]
    · exact after

private theorem rebalanced {k rest} {c : Ctx d (Store d)} (bound : ∀ p, c.sig p ≤ 2 ∧ c.rho p ≤ 2)
    (after : ∀ w : Ctx d (Store d), w.store=c.store → (∀ p, w.sig p=2) → (∀ p, w.rho p=2) → At code s₀ out w (.code k::rest)) :
    At code s₀ out c (.code (rebalanceB k)::rest) := by
  apply sendFold _ bound (by simp); intro w hw sig rho
  apply recvFold _ sig (fun p => rho ▸ (bound p).2) (by simp); intro z hz; exact after z (hz.trans hw)

private theorem mergeLoop {s t} (walk : CheckMerge.MergesTo (d := d) s t) {σ ρ} {k rest}
    (after : At code s₀ out ⟨t,σ,ρ⟩ (.code k::rest)) :
    At code s₀ out ⟨s,σ,ρ⟩ (.code (.loop (fun c => twoCycles c.store) (.set mergeStep .done) k)::rest) := by
  induction walk with
  | done off => apply Tree.tau _ after; simp [Code.prog,RunState.step,bstep,off]
  | pass on _ ih => apply Tree.tau (by simp [Code.prog,RunState.step,bstep,on]; rfl); apply Tree.tau rfl; apply Tree.tau rfl; exact ih after

private abbrev Prog (x : ChunkIO d) := chunkProg d .check x
private def Out (c : Ctx d (Store d)) := (c.store.result,c.store.pi)
private abbrev Typ (x : ChunkIO d) := At (chunkCode d .check) (Store.fresh x) Out
private def ending : Code d (Store d) := .get fun c => if c.store.cgl then .set (fun s => {s with result := .leader}) .halt else .done
private def runGlobal : Code d (Store d) := .get fun c => if c.store.cll then cglB ending else .done
private def setLocal : Code d (Store d) := .set (fun s => {s with cll := !anyCounting s}) runGlobal
private def splitLocal : Code d (Store d) := .get fun c => if anyCounting c.store then rebalanceB (.set finalSplice setLocal) else setLocal

private theorem afterGlobal (x : ChunkIO d) (w : Ctx d (Store d)) (s r : Counts d) (bal : ∑ p, s p = ∑ p, r p) (used : ∀ p, s p+r p=4) :
    Tree (Prog x) 4 ⟨w,[.code (.set (fun t => {t with cgl := allZero t}) ending)],none⟩ s r := by
  apply Tree.tau rfl; apply Tree.tau rfl
  cases h : allZero w.store <;> simp only [h,Bool.false_eq_true,↓reduceIte]
  · apply Tree.tau rfl; exact Tree.done rfl bal used
  · apply Tree.tau rfl; exact Tree.done rfl bal used

private theorem splitTree {x : ChunkIO d} {c : Ctx d (Store d)} (hp : IsPairing c.store.pi)
    (ledger : Ledger c.store c.sig c.rho) (stop : firstUnclassified c.store = none) : Typ x c [.code splitLocal] := by
  apply Tree.tau rfl
  cases h : anyCounting c.store with
  | false =>
    change Typ x c [.code (if anyCounting c.store then _ else _)]
    simp only [h,Bool.false_eq_true,↓reduceIte]; apply Tree.tau rfl; apply Tree.tau rfl
    simp only [h,Bool.not_false,↓reduceIte]; apply CheckParallel.globalTree (ctx := {c with store := {c.store with cll := true}}) hp (twoUsed ledger stop h) ledger.balanced
    exact afterGlobal x
  | true =>
    change Typ x c [.code (if anyCounting c.store then _ else _)]; simp only [h,↓reduceIte]
    apply rebalanced (atMostTwo ledger); intro w same sent consumed
    have preserve (s : Store d) : (finalSplice s).pcls = s.pcls := by
      unfold finalSplice; cases gammaCycles s.pi s.W with
      | nil => rfl
      | cons v vs => dsimp only; cases firstPairWith s.pi (fun i => decide (i ∈ v)) <;> cases firstPairWith s.pi (fun i => decide (i ∉ v)) <;> rfl
    have old : anyCounting (finalSplice w.store) = true := by simpa [anyCounting,preserve,same] using h
    apply Tree.tau rfl; apply Tree.tau rfl; apply Tree.tau rfl
    simp only [old,Bool.not_true,Bool.false_eq_true,↓reduceIte]; apply Tree.tau rfl; apply Tree.done rfl
    · simp [sent,consumed]
    · intro p; simp [sent,consumed]

private theorem checkTree (x : ChunkIO d) (hp : IsPairing x.2) : Tree (Prog x) 4 (Prog x).init (fun _ => 0) (fun _ => 0) := by
  apply Tree.tau rfl; apply Tree.tau rfl; apply Tree.tau rfl
  apply CheckProbeLoop.certify (ledger := initial x)
  intro w same ledger ended; apply Tree.tau rfl; apply Tree.tau rfl
  let p := {w.store with probeDone := true}; let s := orientAll p
  have pair : IsPairing s.pi := CheckOrient.orientAllPairing p (same ▸ hp) ledger.disjoint
  obtain ⟨t,walk,_,pair',keep⟩ := CheckMerge.exits s pair ledger.disjoint
  apply mergeLoop (s := s) walk
  apply splitTree pair'
  · rw [keep]; exact ⟨ledger.balanced,ledger.disjoint,ledger.classified,ledger.sent,ledger.consumed⟩
  · rw [keep]; exact ended

/-- Check satisfies all three local conditions for every input pairing and
arbitrary local deliveries (including no arrivals while discharging a peek). -/
theorem conditions (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond1 (chunkProg d .check x) ∧ LocalCond2 (chunkProg d .check x) 4 ∧ LocalCond3 (chunkProg d .check x) :=
  LocalCertificate.conditions (checkTree x hp)

end EulerianLE.CheckChunk
namespace EulerianLE
theorem chunkConditions (r : ℕ) (hr : 1 ≤ r) (id deg : ℕ) (x : ChunkIO deg) (hx : IsPairing x.2) :
    LocalCond1 (chunkProg deg (chunkKind r id) x) ∧
    LocalCond2 (chunkProg deg (chunkKind r id) x) 4 ∧
    LocalCond3 (chunkProg deg (chunkKind r id) x) := by
  unfold chunkKind; simp only [show r ≠ 0 by omega,↓reduceIte]
  split
  · exact CountingChunk.conditions x
  · split
    · exact CheckChunk.conditions x hx
    · exact RelayLedger.conditions x hx
end EulerianLE

namespace EulerianLE.PairProjection
open LocalHistory

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

theorem operation (v : G.V) (h : c.step tag (.op v) = some z) (obs) :
    ∃ a, (view c v obs).opStep = some (view z v a) := by
  cases hs : c.status v with
  | asleep | completed => simp [Config.step, hs] at h
  | running s =>
    cases hi : (P v).step s with
    | send | tau | complete =>
      simp [Config.step, hs, hi] at h; subst z
      refine ⟨obs, ?_⟩
      simp [LConfig.opStep, view, hs, hi, lensFun, updateAt]
    | test gs fl sc =>
      cases hf : fireFrom (c.lens v) gs 0 with
      | none =>
        cases fl <;> simp [Config.step, hs, hi, hf] at h; subst z
        refine ⟨obs, ?_⟩
        simp [LConfig.opStep, view, hs, hi, hf, lensFun] at *
      | some triple =>
        obtain ⟨n,g,i⟩ := triple
        cases ht : g.take <;> simp [Config.step, hs, hi, hf, ht] at h <;> subst z
        all_goals
          refine ⟨Function.update obs i (max (obs i) (c.consumed ⟨v,i⟩ + max g.need 1)), ?_⟩
          simp [LConfig.opStep, view, hs, hi, hf, ht, lensFun, lensAt, updateAt] at *

theorem transition (v : G.V) (e : Event G) (h : c.step tag e = some z) (obs) :
    ∃ a, view z v a = view c v obs ∨ LStep (P v) (view c v obs) (view z v a) := by
  by_cases hv : v = site e
  · subst v
    cases e with
    | op v =>
      obtain ⟨a,op⟩ := operation v h obs
      exact ⟨a,Or.inr (.op _ _ op)⟩
    | wake v =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; exact ⟨obs, Or.inr (by simpa [view, site, lensFun] using (LStep.wake (view c v obs) (by change c.status v = .asleep; assumption)))⟩)
    | deliver p =>
      obtain ⟨v,i⟩ := p
      cases ht : c.transit ⟨v,i⟩ with
      | nil => simp [Config.step, ht] at h
      | cons a tl =>
        by_cases hq : c.Quiet
        · simp [Config.step, ht, hq] at h; subst z
          have hdis : (view c v obs).enabled = false := (viewEnabled c v obs).trans (hq v)
          exact ⟨obs, Or.inr (by simpa [view, site, lensFun, lensAt] using (LStep.deliver (view c v obs) i hdis))⟩
        · simp [Config.step, ht, hq] at h
  · exact ⟨obs, Or.inl (away e h v hv obs)⟩

end EulerianLE.PairProjection
namespace EulerianLE.PairFrame
open BranchProgress
variable {d : ℕ}
abbrev St (d : ℕ) := Stack d (Store d)
abbrev Env (d : ℕ) := Ctx d (Store d)

/-- Even if one input gets a third pulse and the forwarding argument stops
applying, the branch still cannot affect the other pairs' counters. -/
inductive Clean (ports : Finset (Fin d)) : St d → Prop where
  | mk {st}
    (tauEq : ∀ (c z : Env d) s, bstep c st = .tau z s → z.sig = c.sig)
    (tau : ∀ (c z : Env d) s, bstep c st = .tau z s → Clean ports s)
    (sendEq : ∀ (c z : Env d) p s, bstep c st = .send p z s →
      p ∈ ports ∧ z.sig = Function.update c.sig p (c.sig p + 1))
    (send : ∀ (c z : Env d) p s, bstep c st = .send p z s → Clean ports s)
    (testEq : ∀ (c : Env d) g f, bstep c st = .block g f → ∀ p ∈ g.ports,
      p ∈ ports ∧ (f p).1.sig = c.sig)
    (test : ∀ (c : Env d) g f, bstep c st = .block g f → ∀ p ∈ g.ports,
      Clean ports (f p).2) : Clean ports st

private def Good (ports : Finset (Fin d)) (c : Env d) : BStep d (Store d) → Prop
  | .tau z s => z.sig = c.sig ∧ Clean ports s
  | .send p z s => p ∈ ports ∧ z.sig = Function.update c.sig p (c.sig p + 1) ∧ Clean ports s
  | .block g f => ∀ p ∈ g.ports, p ∈ ports ∧ (f p).1.sig = c.sig ∧ Clean ports (f p).2
  | _ => True

private theorem make {ports : Finset (Fin d)} {s : St d} (h : ∀ c, Good ports c (bstep c s)) : Clean ports s := by
  constructor
  · intro c z t e; have a := h c; rw [e] at a; exact a.1
  · intro c z t e; have a := h c; rw [e] at a; exact a.2
  · intro c z p t e; have a := h c; rw [e] at a; exact ⟨a.1,a.2.1⟩
  · intro c z p t e; have a := h c; rw [e] at a; exact a.2.2
  · intro c g f e p hp; have a := h c; rw [e] at a; exact ⟨(a p hp).1,(a p hp).2.1⟩
  · intro c g f e p hp; have a := h c; rw [e] at a; exact (a p hp).2.2

private def Legal (ps : Finset (Fin d)) : ORLine d → Prop
  | .f1 s => s ∈ ps
  | _ => True

private theorem orClean {ps : Finset (Fin d)} (i j : Fin d) (hi : i ∈ ps) (hj : j ∈ ps)
    (k : OrOut → Code d (Store d)) (ret : ∀ o, Clean ps [.code (k o)])
    (l : ORLine d) (leg : Legal ps l) : Clean ps [.orf ⟨i,j,l⟩ k] := by
  have down (m : ORLine d) (lt : depth m < depth l) := orClean i j hi hj k ret m
  apply make; intro c
  cases l with
  | ret o => exact ⟨rfl,ret o⟩
  | i3 | i7 | i12 | f1s | f2s | p11s | p12s =>
    dsimp [bstep,orStep,BStep.sendAt,Good]
    refine ⟨?_,rfl,down _ ?_ ?_⟩
    all_goals first | assumption | (simp [Legal,depth]; done) | (split <;> assumption)
  | i4 | i6 | i8 | i11 | i13 | p3 | f1 | f2 | p11 | p12 =>
    dsimp [bstep,orStep,BStep.takeAt,Good]
    intro p hp
    have mem : p ∈ ps := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      simp only [Legal] at leg
      grind
    refine ⟨mem,rfl,?_⟩
    try split_ifs
    all_goals apply down <;> simp [depth,Legal,mem]
termination_by depth l

private theorem call {ps : Finset (Fin d)} (a : Fin d × Fin d) (i j : Fin d) (hi : i ∈ ps) (hj : j ∈ ps) (b : Bool) :
    Clean ps [.code (.orCall (.participant b) i j (fun o => .set (setOut a o) .done))] := by
  apply make; intro c; refine ⟨rfl,orClean i j hi hj _ ?_ (.p3 b) trivial⟩
  intro o; apply make; intro w; refine ⟨rfl,?_⟩; apply make; intro z; refine ⟨rfl,?_⟩
  apply make; intro u; trivial

private theorem forward (i j : Fin d) {k : Code d (Store d)} (h : Clean {i,j} [.code k]) :
    Clean {i,j} [.code (.consumeAt {i,j} fun p => .send (if p = i then j else i) k)] := by
  apply make; intro c p hp; refine ⟨hp,rfl,?_⟩
  apply make; intro z; refine ⟨?_,rfl,h⟩; split <;> simp

theorem initial (a : Fin d × Fin d) : Clean {a.1,a.2} [.code (relayBranch a)] := by
  obtain ⟨i,j⟩ := a
  unfold relayBranch; apply forward; apply forward
  apply make; intro c; dsimp [bstep,Good]; split
  · refine ⟨rfl,?_⟩; apply make; intro w; exact ⟨rfl,call _ _ _ (by simp) (by simp) _⟩
  · refine ⟨rfl,?_⟩; apply make; intro w; refine ⟨rfl,?_⟩
    apply make; intro z p hp; refine ⟨hp,rfl,?_⟩; apply make; intro u
    refine ⟨rfl,call _ _ _ ?_ ?_ _⟩ <;> split_ifs <;> simp

end EulerianLE.PairFrame

namespace EulerianLE.PairScript
open PairFrame
variable {d : ℕ}

/-- The numbers k,l count completed forwards from i and j. A branch can
also have an input reserved by a peek, or one forward awaiting its send. -/
inductive Mode (d : ℕ) where
  | clear
  | held (p : Fin d)
  | owed (p : Fin d)
  deriving DecidableEq

def Posted (i j : Fin d) (c : Env d) : Prop :=
  c.store.qout i = some (.one false) ∧ c.store.qout j = some (.one false)

abbrev Pred (d : ℕ) := ℕ → ℕ → Mode d → Bool → St d → Prop

def Take (next : Pred d) (i j : Fin d) (k l : ℕ) (p : Fin d) (s : St d) : Prop :=
  (p = i → k < 2 → next k l (.owed i) false s) ∧
  (p = j → l < 2 → next k l (.owed j) false s)

/-- For a capped relay no witness, reflected result or zero can be written.
The output and pairing inherited from the initial chunk survive the join. -/
def Preserves (a z : Store d) : Prop :=
  z.pi = a.pi ∧ z.result = a.result ∧ z.term = a.term ∧ ∀ p, z.qout p = a.qout p ∨ z.qout p = some (.one false)

theorem Preserves.same (a : Store d) : Preserves a a := ⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩

def Rule (c : Env d) (next : Pred d) (i j : Fin d) (k l : ℕ) (m : Mode d) (paid : Bool) : BStep d (Store d) → Prop
  | .finished => m = .clear ∧ paid = true ∧ k = 2 ∧ l = 2
  | .halt => False
  | .tau z s => m = .clear ∧ Preserves c.store z.store ∧ ∃ b, (b = true → paid = true ∨ Posted i j z) ∧ next k l .clear b s
  | .send p _ s =>
      (m = .owed i ∧ p = j ∧ next (k+1) l .clear false s) ∨
      (m = .owed j ∧ p = i ∧ next k (l+1) .clear false s)
  | .block g f =>
      g.need = 1 ∧
      ((m = .clear ∧ g.ports = {i,j} ∧ k+l < 4) ∨
        (∃ p, m = .held p ∧ g.ports = {p} ∧ g.take = true)) ∧
      ∀ p ∈ g.ports, if g.take then Take next i j k l p (f p).2
        else next k l .clear false (f p).2 ∨ next k l (.held p) false (f p).2

def Script (i j : Fin d) : ℕ → Pred d
  | 0 => fun k l m paid s => s = [] ∧ m = .clear ∧ paid = true ∧ k = 2 ∧ l = 2
  | n+1 => fun k l m paid s => ∀ c : Env d, c.sig i = l → c.sig j = k →
      Rule c (Script i j n) i j k l m paid (bstep c s)

variable {i j : Fin d} {k l n : ℕ} {s : St d} {m : Mode d} {paid : Bool}

theorem swap (h : Script i j n k l m paid s) : Script j i n l k m paid s := by
  induction n generalizing k l m paid s with
  | zero => obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    intro c hj hi
    specialize h c hi hj
    cases he : bstep c s <;> rw [he] at h
    · exact ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩
    · exact h
    · obtain ⟨eq,keep,b,cert,tail⟩ := h
      refine ⟨eq,keep,b,fun hb => ?_,ih tail⟩
      exact (cert hb).imp_right And.symm
    · rcases h with ⟨a,b,r⟩ | ⟨a,b,r⟩
      · exact Or.inr ⟨a,b,ih r⟩
      · exact Or.inl ⟨a,b,ih r⟩
    · rename_i g f
      obtain ⟨need,shape,step⟩ := h
      refine ⟨need,?_,?_⟩
      · simpa only [Finset.pair_comm j i,Nat.add_comm l k] using shape
      · intro p hp; specialize step p hp
        cases ht : g.take <;> simp only [ht,Bool.false_eq_true,↓reduceIte] at step ⊢
        · exact step.imp (fun a => ih a) (fun a => ih a)
        · exact ⟨fun e b => ih (step.2 e b),fun e b => ih (step.1 e b)⟩

theorem sendI {t : St d} (eq : ∀ c, ∃ z, bstep c s = .send j z t)
    (go : Script i j n (k+1) l .clear false t) : Script i j (n+1) k l (.owed i) false s := by
  intro c _ _; obtain ⟨z,hz⟩ := eq c; rw [hz]; exact Or.inl ⟨rfl,rfl,go⟩

theorem sendJ {t : St d} (eq : ∀ c, ∃ z, bstep c s = .send i z t)
    (go : Script i j n k (l+1) .clear false t) : Script i j (n+1) k l (.owed j) false s := by
  intro c _ _; obtain ⟨z,hz⟩ := eq c; rw [hz]; exact Or.inr ⟨rfl,rfl,go⟩

theorem both (small : k+l < 4) {f : Fin d → St d}
    (eq : ∀ c, ∃ g : Fin d → Env d × St d, bstep c s = .block ⟨1,{i,j},true⟩ g ∧ ∀ p, (g p).2 = f p)
    (left : k < 2 → Script i j n k l (.owed i) false (f i))
    (right : l < 2 → Script i j n k l (.owed j) false (f j)) : Script i j (n+1) k l .clear false s := by
  intro c _ _; obtain ⟨g,e,r⟩ := eq c; rw [e]
  refine ⟨rfl,Or.inl ⟨rfl,rfl,small⟩,?_⟩
  intro p _; rw [r]; exact ⟨fun e => by subst p; exact left,fun e => by subst p; exact right⟩

end EulerianLE.PairScript

namespace EulerianLE.PairScript
open PairFrame
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {n : ℕ}

def Finish (a : Fin d × Fin d) (o : OrOut) : Code d (Store d) := .set (setOut a o) .done
def AtOR (a : Fin d × Fin d) (i j : Fin d) (l : ORLine d) : St d := [.orf ⟨i,j,l⟩ (Finish a)]
def Call (a : Fin d × Fin d) (i j : Fin d) (b : Bool) : Code d (Store d) :=
  .orCall (.participant b) i j (Finish a)

private theorem empty (i j : Fin d) (n : ℕ) : Script i j n 2 2 .clear true [] := by
  cases n with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n => intro _ _ _; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem reported (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j (n+3) 2 2 .clear false (AtOR a i j (.ret (.one false))) := by
  intro c _ _; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
  intro w _ _; refine ⟨rfl,⟨rfl,rfl,rfl,?_⟩,true,?_,?_⟩
  · intro p; by_cases hp : p = a.1 <;> by_cases hq : p = a.2 <;> simp [setOut,Function.update,hp,hq]
  · intro _; right; rcases ends with rfl | rfl <;> simp [Posted,setOut,Function.update]
  · intro z _ _; exact ⟨rfl,Preserves.same _,true,fun _ => Or.inl rfl,empty i j n⟩

/-- After three forwards only the deficient input can still be taken.
The split case has clockwise count 0 or 1 after the remaining pulse;
the double case has count 0. -/
private theorem last (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) {k l w : ℕ}
    (pattern : (k=1 ∧ l=2 ∧ w=0) ∨ (k=2 ∧ l=1 ∧ w≤1)) :
    Script i j (n+5) k l .clear false (AtOR a i j (.f2 w)) := by
  refine both (f := fun p => AtOR a i j (.f2s p (w + if p = i then 1 else 0))) (by omega)
    (fun c => ⟨_,rfl,fun _ => rfl⟩) ?_ ?_
  · intro h; obtain ⟨rfl,rfl,rfl⟩ := (show k=1 ∧ l=2 ∧ w=0 by omega)
    intro c _ _
    simp only [AtOR,bstep,orStep,BStep.sendAt,if_true,Rule]
    exact Or.inl ⟨trivial,trivial,reported ends⟩
  · intro h; obtain ⟨rfl,rfl,hw⟩ := (show k=2 ∧ l=1 ∧ w≤1 by omega)
    intro c _ _
    have nw : w ≠ 2 := by omega
    simp only [AtOR,bstep,orStep,BStep.sendAt,ne.symm,if_false,Nat.add_zero,nw,Rule]
    exact Or.inr ⟨trivial,trivial,reported ends⟩

private theorem waitI (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j (n+7) 1 1 (.held i) false (AtOR a i j (.f1 i)) := by
  intro c _ _; refine ⟨rfl,Or.inr ⟨i,rfl,rfl,rfl⟩,?_⟩
  intro p hp; have eq : p = i := Finset.mem_singleton.mp hp; subst p
  refine ⟨fun _ _ => ?_,fun h => (ne h).elim⟩
  intro z _ _
  simp only [AtOR,bstep,orStep,BStep.takeAt,BStep.sendAt,if_true,Rule]
  exact Or.inl ⟨trivial,trivial,last ne ends (Or.inr ⟨rfl,rfl,by decide⟩)⟩

private theorem waitJ (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) {k l : ℕ}
    (pattern : (k=1 ∧ l=1) ∨ (k=2 ∧ l=0)) :
    Script i j (n+7) k l (.held j) false (AtOR a i j (.f1 j)) := by
  intro c _ _; refine ⟨rfl,Or.inr ⟨j,rfl,rfl,rfl⟩,?_⟩
  intro p hp; have eq : p = j := Finset.mem_singleton.mp hp; subst p
  refine ⟨fun h => (ne.symm h).elim,fun _ _ => ?_⟩
  intro z _ _
  simp only [AtOR,bstep,orStep,BStep.takeAt,BStep.sendAt,ne.symm,if_false,Rule]
  exact Or.inr ⟨trivial,trivial,last ne ends (by omega)⟩

/-- A participant with a true bit can reflect only after consuming a third
pulse at its clockwise input. That continuation is outside the cap. -/
theorem participant (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) {k l : ℕ} {b : Bool}
    (pattern : (k=1 ∧ l=1 ∧ b=false) ∨ (k=2 ∧ l=0)) :
    Script i j (n+9) k l .clear false [.code (Call a i j b)] := by
  intro c _ _; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
  intro z _ _; refine ⟨rfl,Or.inl ⟨rfl,rfl,by rcases pattern with h|h <;> omega⟩,?_⟩
  intro p hp; right
  change p ∈ ({i,j} : Finset (Fin d)) at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  change Script i j (n+7) k l (.held p) false (AtOR a i j (if p = j ∨ b = false then .f1 p else .p11))
  rcases hp with hp | hp <;> subst p
  · rcases pattern with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [if_pos (Or.inr rfl)]; exact waitI ne ends
    · suffices ∀ q, q = ORLine.f1 i ∨ q = .p11 → Script i j (n+7) 2 0 (.held i) false (AtOR a i j q) by
        apply this; split <;> simp
      rintro q (rfl|rfl) <;> intro w _ _ <;> refine ⟨rfl,Or.inr ⟨i,rfl,rfl,rfl⟩,?_⟩
      all_goals
        intro p hp; have eq : p = i := Finset.mem_singleton.mp hp; subst p
        exact ⟨fun _ h => (by omega),fun e => (ne e).elim⟩
  · rw [if_pos (Or.inl rfl)]; exact waitJ ne ends (pattern.imp_left fun h => ⟨h.1,h.2.1⟩)

end EulerianLE.PairScript

namespace EulerianLE.PairScript
open PairFrame
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d}

private def BitCall (a : Fin d × Fin d) (i j p : Fin d) : Code d (Store d) := .get fun c =>
  Call a i j (decide (p = i) && c.store.pi.any fun b => decide (c.store.qcls b.1 ≠ .nonCounting))

private theorem double (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j 12 2 0 .clear false [.code (.set (setQcls a .nonCounting)
      (.waitAt 1 {i,j} (BitCall a i j)))] := by
  intro c _ _; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
  intro z _ _; refine ⟨rfl,Or.inl ⟨rfl,rfl,by decide⟩,?_⟩
  intro p _; left; intro w _ _
  exact ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,participant (n := 0) ne ends (Or.inr ⟨rfl,rfl⟩)⟩

private def classify (i j : Fin d) : Code d (Store d) := .get fun c =>
  if c.sig i = 1 ∧ c.sig j = 1 then .set (setQcls (i,j) .counting) (Call (i,j) j i false)
  else
    let cw := if c.sig i = 2 then i else j
    .set (setQcls (i,j) .nonCounting) <| .waitAt 1 {i,j} (BitCall (i,j) (if cw=i then j else i) cw)

private theorem classified (ne : i ≠ j) {k l : ℕ} (sum : k+l=2) :
    Script i j 13 k l .clear false [.code (classify i j)] := by
  intro c hi hj; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
  rcases (show (k=1 ∧ l=1) ∨ (k=2 ∧ l=0) ∨ (k=0 ∧ l=2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [hi,hj,and_self,if_true]
    intro z _ _; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
    exact swap (participant (n := 2) ne.symm (Or.inr rfl) (Or.inl ⟨rfl,rfl,rfl⟩))
  · simpa [hi,hj,ne.symm] using (double ne (Or.inl rfl))
  · simpa [hi,hj,Finset.pair_comm j i] using (swap (double ne.symm (Or.inr rfl)))

private def fwd (i j : Fin d) (b : Code d (Store d)) : Code d (Store d) :=
  .consumeAt {i,j} fun p => .send (if p=i then j else i) b

private theorem forward {b : Code d (Store d)} {n t : ℕ} (ne : i ≠ j) (small : t < 4)
    (next : ∀ k l, k+l=t+1 → Script i j n k l .clear false [.code b]) :
    ∀ k l, k+l=t → Script i j (n+2) k l .clear false [.code (fwd i j b)] := by
  intro k l sum
  refine both (f := fun p => [.code (.send (if p=i then j else i) b)]) (by omega)
    (fun c => ⟨_,rfl,fun _ => rfl⟩) ?_ ?_
  · intro _; rw [if_pos rfl]; intro c _ _; exact Or.inl ⟨rfl,rfl,next _ _ (by omega)⟩
  · intro _; rw [if_neg ne.symm]; intro c _ _; exact Or.inr ⟨rfl,rfl,next _ _ (by omega)⟩

theorem start (ne : i ≠ j) : Script i j 17 0 0 .clear false [.code (relayBranch (i,j))] := by
  change Script i j 17 0 0 .clear false [.code (fwd i j (fwd i j (classify i j)))]
  exact forward (t := 0) ne (by decide) (forward (t := 1) ne (by decide) (fun _ _ => classified ne)) 0 0 rfl

end EulerianLE.PairScript

namespace EulerianLE.PairCell
open PairFrame PairScript
variable {d : ℕ} {i j p : Fin d} {seen : Prop} {q r s : Fin d → ℕ} {st st' : St d} {c z : Env d}

def Fit (i j : Fin d) (q r s : Fin d → ℕ) (m : Mode d) : Prop :=
  r i = s j + (if m = .owed i then 1 else 0) ∧
  r j = s i + (if m = .owed j then 1 else 0) ∧
  ∀ p, m = .held p → (p = i ∨ p = j) ∧ 0 < q p

def Tracks (i j : Fin d) (seen : Prop) (q r s : Fin d → ℕ) (st : St d) : Prop :=
  r i ≤ 2 → r j ≤ 2 → ∃ n m b, Script i j n (s j) (s i) m b st ∧ Fit i j q r s m ∧ (b = true → seen)

theorem move {q' r' s' : Fin d → ℕ} (h : Tracks i j seen q r s st)
    (qi : q i ≤ q' i) (qj : q j ≤ q' j) (ri : r' i = r i) (rj : r' j = r j)
    (si : s' i = s i) (sj : s' j = s j) : Tracks i j seen q' r' s' st := by
  intro x y; rw [ri] at x; rw [rj] at y
  obtain ⟨n,m,b,script,⟨l,w,held⟩,posted⟩ := h x y
  refine ⟨n,m,b,by rwa [si,sj],⟨by rwa [ri,sj],by rwa [rj,si],?_⟩,posted⟩
  intro p hp; obtain ⟨mem,pos⟩ := held p hp
  exact ⟨mem,lt_of_lt_of_le pos (by rcases mem with rfl|rfl <;> assumption)⟩

theorem unfoldStep (h : Tracks i j seen q r s st) (sig : c.sig = s) (x : r i ≤ 2) (y : r j ≤ 2) :
    ∃ n m b, Rule c (Script i j n) i j (s j) (s i) m b (bstep c st) ∧ Fit i j q r s m ∧ (b = true → seen) := by
  obtain ⟨n,m,b,script,fit,posted⟩ := h x y
  cases n with
  | zero => obtain ⟨rfl,e,a,l,w⟩ := script; exact ⟨0,m,b,⟨e,a,l,w⟩,fit,posted⟩
  | succ n => exact ⟨n,m,b,script c (congrFun sig _) (congrFun sig _),fit,posted⟩

theorem safe (h : Tracks i j seen q r s st) (x : r i ≤ 2) (y : r j ≤ 2) : s j ≤ r i ∧ s i ≤ r j := by
  obtain ⟨_,_,_,_,⟨a,b,_⟩,_⟩ := h x y; omega

theorem tau (h : Tracks i j seen q r s st) (sig : c.sig = s) (e : bstep c st = .tau z st')
    (record : Posted i j z → seen) : Tracks i j seen q r s st' := by
  intro x y; obtain ⟨n,m,b,rule,fit,post⟩ := unfoldStep h sig x y; rw [e] at rule
  obtain ⟨rfl,_,b',w,t⟩ := rule
  exact ⟨n,_,b',t,fit,fun hb => (w hb).elim post record⟩

theorem send (ne : i ≠ j) (h : Tracks i j seen q r s st) (sig : c.sig = s) (e : bstep c st = .send p z st') :
    Tracks i j seen q r (Function.update s p (s p + 1)) st' := by
  intro x y; obtain ⟨n,m,b,rule,fit,_⟩ := unfoldStep h sig x y; rw [e] at rule
  rcases rule with ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩
  all_goals
    refine ⟨n,.clear,false,?_,?_,by simp⟩
    · simpa [ne,ne.symm] using t
    · simp [Fit,ne,ne.symm] at fit ⊢; exact fit

theorem test (ne : i ≠ j) (h : Tracks i j seen q r s st) (sig : c.sig = s)
    {g : Guard d} {f} (e : bstep c st = .block g f) (mem : p ∈ g.ports) (inside : p = i ∨ p = j)
    (pos : 0 < q p) : Tracks i j seen (if g.take then Function.update q p (q p-1) else q)
      (if g.take then Function.update r p (r p+1) else r) s (f p).2 := by
  cases take : g.take with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]; intro x y
    obtain ⟨n,m,b,rule,fit,_⟩ := unfoldStep h sig x y; rw [e] at rule
    obtain ⟨_,shape,w⟩ := rule
    have mc : m = .clear := shape.elim And.left (by rintro ⟨_,_,_,a⟩; simp [take] at a)
    subst m; specialize w p mem; rw [if_neg (by simp [take])] at w
    rcases w with a|a
    · exact ⟨n,_,false,a,fit,by simp⟩
    · refine ⟨n,.held p,false,a,?_,by simp⟩
      simp [Fit] at fit ⊢; exact ⟨fit.1,fit.2,inside,pos⟩
  | true =>
    simp only [↓reduceIte]; intro x y
    have prev (a) : r a ≤ Function.update r p (r p + 1) a := by simp [Function.update]; split <;> simp_all
    obtain ⟨n,m,b,rule,fit,_⟩ := unfoldStep h sig ((prev _).trans x) ((prev _).trans y); rw [e] at rule
    obtain ⟨_,shape,w⟩ := rule
    have counts : r i = s j ∧ r j = s i := by
      rcases shape with ⟨rfl,_⟩ | ⟨u,rfl,_⟩ <;> simpa [Fit] using And.intro fit.1 fit.2.1
    specialize w p mem; rw [if_pos take] at w
    rcases inside with rfl|rfl
    · refine ⟨n,.owed _,false,w.1 rfl ?_,?_,by simp⟩
      · simp at x; omega
      · simp [Fit,ne,ne.symm,counts.1,counts.2]
    · refine ⟨n,.owed _,false,w.2 rfl ?_,?_,by simp⟩
      · simp at y; omega
      · simp [Fit,ne,ne.symm,counts.1,counts.2]

/-- At a scheduler boundary there is no send in progress and no singleton
wait can be blocked. A finished pair must have posted its result. -/
theorem still (h : Tracks i j seen q r s st) (sig : c.sig = s)
    (x : q i + r i ≤ 2) (y : q j + r j ≤ 2)
    (idle : bstep c st = .finished ∨ ∃ g f, bstep c st = .block g f ∧ ∀ p ∈ g.ports, q p < max g.need 1) :
    q i + r i = s j ∧ q j + r j = s i ∧ (s i = 2 → s j = 2 → seen) := by
  obtain ⟨_,m,b,rule,fit,paid⟩ := unfoldStep h sig (by omega) (by omega)
  rcases idle with e | ⟨g,f,e,absent⟩
  · rw [e] at rule; obtain ⟨rfl,b',sj,si⟩ := rule
    simp [Fit] at fit; exact ⟨by omega,by omega,fun _ _ => paid b'⟩
  · rw [e] at rule; obtain ⟨need,shape,_⟩ := rule
    rw [need] at absent
    rcases shape with ⟨rfl,ports,small⟩ | ⟨p,rfl,ports,_⟩
    · have a := absent i (by simp [ports]); have b := absent j (by simp [ports])
      simp [Fit] at fit; refine ⟨by omega,by omega,?_⟩; intros; omega
    · have a := absent p (by simp [ports]); have w := (fit.2.2 p rfl).2; omega

theorem done (h : Tracks i j seen q r s []) (x : r i ≤ 2) (y : r j ≤ 2) :
    s i = 2 ∧ s j = 2 ∧ r i = 2 ∧ r j = 2 ∧ seen := by
  let env : Env d := ⟨Store.fresh (.none,[]),s,fun _ => 0⟩
  obtain ⟨_,m,b,rule,fit,paid⟩ := unfoldStep (c := env) h rfl x y
  change m = .clear ∧ b = true ∧ s j = 2 ∧ s i = 2 at rule
  obtain ⟨rfl,b',sj,si⟩ := rule
  simp [Fit] at fit; exact ⟨si,sj,by omega,by omega,paid b'⟩

end EulerianLE.PairCell

namespace EulerianLE.PairFocus
open PairFrame PairCell ChunkParallel
variable {d : ℕ} {i j : Fin d} {seen : Prop} {q r s : Fin d → ℕ} {bs : List (St d)} {c z : Env d}

/-- Observe one stored pair. Even an uncapped neighboring branch cannot
change either counter, nor consume either of the observed inputs. -/
structure Focus (i j : Fin d) (seen : Prop) (q r s : Fin d → ℕ) (bs : List (St d)) (n : ℕ) : Prop where
  here : ∃ st, bs[n]? = some st ∧ Clean {i,j} st ∧ Tracks i j seen q r s st
  away : ∀ k, k ≠ n → ∀ st, bs[k]? = some st → ∃ ps : Finset (Fin d), i ∉ ps ∧ j ∉ ps ∧ Clean ps st

variable {n a : ℕ} {st t : St d}

private theorem separated {xs : Pairs d} (nd : (xs.flatMap fun b => [b.1,b.2]).Nodup)
    (hi : xs[n]? = some (i,j)) {b : Fin d × Fin d} (hb : xs[a]? = some b) (ne : a ≠ n) :
    i ∉ ({b.1,b.2} : Finset (Fin d)) ∧ j ∉ ({b.1,b.2} : Finset (Fin d)) := by
  induction xs generalizing n a with
  | nil => simp at hi
  | cons x xs ih =>
    change (x.1 :: x.2 :: xs.flatMap fun b => [b.1,b.2]).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    cases n <;> cases a
    · contradiction
    · simp at hi; subst x; simp only [List.getElem?_cons_succ] at hb
      have mem : b ∈ xs := List.mem_of_getElem? hb
      simp only [List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at nd
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun h => nd.1.2 ⟨b,mem,h⟩,fun h => nd.2.1 ⟨b,mem,h⟩⟩
    · simp at hb; subst x; simp only [List.getElem?_cons_succ] at hi
      have mem : (i,j) ∈ xs := List.mem_of_getElem? hi
      simp only [List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at nd
      simp only [Finset.mem_insert,Finset.mem_singleton]
      have l : ¬ (b.1 = i ∨ b.1 = j) := fun h => nd.1.2 ⟨(i,j),mem,h⟩
      have r : ¬ (b.2 = i ∨ b.2 = j) := fun h => nd.2.1 ⟨(i,j),mem,h⟩
      grind
    · exact ih nd.2.2 hi hb (by omega)

theorem initial {xs : Pairs d} (hp : IsPairing xs) (sel : xs[n]? = some (i,j)) (ne : i ≠ j)
    (zero : ∀ p, s p = 0 ∧ r p = 0) :
    Focus i j seen q r s ((xs.map relayBranch).map fun b => [.code b]) n := by
  constructor
  · refine ⟨[.code (relayBranch (i,j))],by simp [sel],PairFrame.initial (i,j),?_⟩
    intro _ _; refine ⟨17,.clear,false,?_,?_,by simp⟩
    · rw [(zero i).1,(zero j).1]; exact PairScript.start ne
    · simp [Fit,(zero i).1,(zero i).2,(zero j).1,(zero j).2]
  · intro k diff u eq
    simp only [List.getElem?_map] at eq
    cases hb : xs[k]? with
    | none => simp [hb] at eq
    | some b =>
      simp [hb] at eq; subst u
      have dis := separated (hp.nodup_iff.mpr (List.nodup_finRange _)) sel hb diff
      exact ⟨_,dis.1,dis.2,PairFrame.initial _⟩

theorem push (h : Focus i j seen q r s bs n) (p : Fin d) :
    Focus i j seen (Function.update q p (q p + 1)) r s bs n := by
  obtain ⟨u,sel,cl,tr⟩ := h.here
  have mono (x : Fin d) : q x ≤ Function.update q p (q p + 1) x := by
    by_cases e : x = p <;> simp [e]
  exact ⟨⟨u,sel,cl,move tr (mono _) (mono _) rfl rfl rfl rfl⟩,h.away⟩

private theorem update {q' r' s' : Fin d → ℕ} (h : Focus i j seen q r s bs n) (sel : bs[a]? = some st)
    (clean : ∀ ps, Clean ps st → Clean ps t ∧ ∀ p ∉ ps, q p ≤ q' p ∧ r' p = r p ∧ s' p = s p)
    (own : Clean {i,j} st → Tracks i j seen q r s st → Tracks i j seen q' r' s' t) :
    Focus i j seen q' r' s' (bs.set a t) n := by
  have atNew : (bs.set a t)[a]? = some t := by simp [List.getElem?_eq_some_iff.mp sel |>.choose]
  constructor
  · obtain ⟨u,eq,cl,tr⟩ := h.here
    by_cases e : a = n
    · subst a; rw [eq] at sel; cases sel; exact ⟨t,atNew,(clean _ cl).1,own cl tr⟩
    · obtain ⟨ps,hi,hj,other⟩ := h.away a e st sel
      have same := (clean ps other).2
      obtain ⟨qi,ri,si⟩ := same i hi; obtain ⟨qj,rj,sj⟩ := same j hj
      exact ⟨u,by simpa [List.getElem?_set,e,Ne.symm e] using eq,cl,move tr qi qj ri rj si sj⟩
  · intro k kn u eu; by_cases e : k = a
    · subst k; rw [atNew] at eu; cases eu
      obtain ⟨ps,hi,hj,other⟩ := h.away a kn st sel
      exact ⟨ps,hi,hj,(clean ps other).1⟩
    · exact h.away k kn u (by simpa [List.getElem?_set,e,Ne.symm e] using eu)

private theorem footprint (h : Focus i j seen q r s bs n) (sel : bs[a]? = some st) : ∃ ps, Clean ps st := by
  by_cases e : a = n
  · subst a; obtain ⟨u,eq,cl,_⟩ := h.here; rw [eq] at sel; cases sel; exact ⟨_,cl⟩
  · obtain ⟨ps,_,_,cl⟩ := h.away a e _ sel; exact ⟨_,cl⟩

theorem tau (h : Focus i j seen q r s bs n) (sig : c.sig = s) (pick : Pick c bs a (.tau z t))
    (record : PairScript.Posted i j z → seen) : z.sig = s ∧ Focus i j seen q r s (bs.set a t) n := by
  obtain ⟨u,sel,e⟩ := pick
  have step (ps) (cl : Clean ps u) : z.sig = c.sig ∧ Clean ps t := by
    cases cl with | mk he ht _ _ _ _ => exact ⟨he _ _ _ e,ht _ _ _ e⟩
  obtain ⟨ps,cl⟩ := footprint h sel
  exact ⟨(step _ cl).1.trans sig,update h sel (fun _ k => ⟨(step _ k).2,fun _ _ => ⟨le_rfl,rfl,rfl⟩⟩)
    (fun _ tr => PairCell.tau tr sig e record)⟩

theorem send (ne : i ≠ j) (h : Focus i j seen q r s bs n) (sig : c.sig = s) {p}
    (pick : Pick c bs a (.send p z t)) : z.sig = Function.update s p (s p + 1) ∧
    Focus i j seen q r (Function.update s p (s p + 1)) (bs.set a t) n := by
  obtain ⟨u,sel,e⟩ := pick
  have step (ps) (cl : Clean ps u) : p ∈ ps ∧ z.sig = Function.update s p (s p + 1) ∧ Clean ps t := by
    cases cl with | mk _ _ he hs _ _ =>
      obtain ⟨used,eq⟩ := he _ _ _ _ e
      exact ⟨used,by rwa [← sig],hs _ _ _ _ e⟩
  obtain ⟨ps,cl⟩ := footprint h sel
  refine ⟨(step _ cl).2.1,update h sel ?_ (fun _ tr => PairCell.send ne tr sig e)⟩
  intro us k; obtain ⟨mem,_,cl'⟩ := step _ k; refine ⟨cl',?_⟩
  intro x hx; have diff : x ≠ p := by intro eq; subst x; contradiction
  exact ⟨le_rfl,rfl,Function.update_of_ne diff _ _⟩

theorem test (ne : i ≠ j) (h : Focus i j seen q r s bs n) (sig : c.sig = s) {p g f}
    (pick : Pick c bs a (.block g f)) (mem : p ∈ g.ports) (pos : 0 < q p) : (f p).1.sig = s ∧
    Focus i j seen (if g.take then Function.update q p (q p-1) else q)
      (if g.take then Function.update r p (r p+1) else r) s (bs.set a (f p).2) n := by
  obtain ⟨u,sel,e⟩ := pick
  have step (ps) (cl : Clean ps u) : p ∈ ps ∧ (f p).1.sig = s ∧ Clean ps (f p).2 := by
    cases cl with | mk _ _ _ _ he hb =>
      obtain ⟨used,eq⟩ := he _ _ _ e _ mem
      exact ⟨used,eq.trans sig,hb _ _ _ e _ mem⟩
  obtain ⟨ps,cl⟩ := footprint h sel
  refine ⟨(step _ cl).2.1,update h sel ?_ ?_⟩
  · intro us k; obtain ⟨used,_,cl'⟩ := step _ k; refine ⟨cl',?_⟩
    intro x hx; have diff : x ≠ p := by intro eq; subst x; contradiction
    cases g.take <;> simp [diff]
  · intro k tr; exact PairCell.test ne tr sig e mem (by simpa using (step _ k).1) pos

end EulerianLE.PairFocus

namespace EulerianLE.PairParallel
open PairFrame PairFocus PairCell ChunkParallel BranchProgress
variable {d : ℕ} {i j : Fin d} {seen : Prop} {n : ℕ}

def Out (ctx : Env d) := (ctx.store.result,ctx.store.pi)
abbrev Prog (x : ChunkIO d) := chunkProg d .relay x
variable {x : ChunkIO d} {c z : LConfig (Prog x)}

def Paid (i j : Fin d) (seen : Prop) (c : LConfig (Prog x)) := c.consumed i ≤ 2 → c.consumed j ≤ 2 →
  c.sent i = 2 ∧ c.sent j = 2 ∧ c.consumed i = 2 ∧ c.consumed j = 2 ∧ seen

def Record (i j : Fin d) (seen : Prop) (z : LConfig (Prog x)) :=
  ∀ st : RunState d (Store d), z.status = .running st → PairScript.Posted i j st.ctx → seen

def Watching (i j : Fin d) (seen : Prop) (n : ℕ) (ctx : Env d) (bs : List (St d)) (c : LConfig (Prog x)) :=
  ctx.sig = c.sent ∧ Focus i j seen c.queue c.consumed c.sent bs n

private theorem positive {q : Fin d → ℕ} {gs k u g p} (h : fireFrom q gs k = some (u,g,p)) : 0 < q p := by
  induction gs generalizing k with
  | nil => simp [fireFrom] at h
  | cons a gs ih =>
    cases hs : a.select q with
    | none => exact ih (by simpa [fireFrom,hs] using h)
    | some v =>
      simp [fireFrom,hs] at h; obtain ⟨rfl,rfl,rfl⟩ := h
      have ok := List.find?_some hs; simp at ok; omega

theorem advance (ne : i ≠ j) {ctx main bs N}
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (watch : Watching i j seen n ctx bs c) (cap : Capacity bs N)
    (op : c.opStep = some z) (record : Record i j seen z) :
    (∃ ctx', z.status = .running ⟨ctx',main,none⟩ ∧ Paid i j seen z) ∨
    ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Watching i j seen n ctx' bs' z ∧ Capacity bs' M := by
  obtain ⟨sig,focus⟩ := watch
  let st : (Prog x).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs Out ((Prog x).step st) := dispatch ..
  have next := BranchProgress.advance (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) cap hs op
  simp only [LConfig.opStep,hs] at op; generalize hi : (Prog x).step st = instr at ins op
  cases ins with
  | join empty =>
    cases Option.some.inj op
    obtain ⟨u,sel,_,tr⟩ := focus.here
    obtain rfl := empty u (List.mem_of_getElem? sel)
    exact Or.inl ⟨_,rfl,fun a b => PairCell.done tr a b⟩
  | halt _ _ =>
    cases Option.some.inj op; rcases next with h|⟨_,_,_,_,h,_⟩ <;> cases h
  | tau a w t pick =>
    obtain ⟨m,lt,cap'⟩ := tauLess cap pick
    cases Option.some.inj op; right
    exact ⟨m,lt,w,_,rfl,PairFocus.tau focus sig pick (record _ rfl),cap'⟩
  | send a p w t pick =>
    obtain ⟨m,lt,cap'⟩ := sendLess cap pick
    cases Option.some.inj op; right
    exact ⟨m,lt,w,_,rfl,PairFocus.send ne focus sig pick,cap'⟩
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨u,g,p⟩ := triple; obtain ⟨mem,a,f,pick,hsc⟩ := win _ _ _ _ hf
      obtain ⟨m,lt,cap'⟩ := testLess cap pick mem
      have watch' := PairFocus.test ne focus sig pick mem (positive hf)
      cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;> right <;> refine ⟨m,lt,_,_,rfl,?_,cap'⟩ <;>
        simpa [Watching,ht] using watch'

theorem settled {ctx main bs} (hs : c.status = .running ⟨ctx,main,some bs⟩) (watch : Watching i j seen n ctx bs c)
    (off : c.enabled = false) (a : c.queue i + c.consumed i ≤ 2) (b : c.queue j + c.consumed j ≤ 2) :
    c.queue i + c.consumed i = c.sent j ∧ c.queue j + c.consumed j = c.sent i ∧ (c.sent i = 2 → c.sent j = 2 → seen) := by
  obtain ⟨sig,focus⟩ := watch
  obtain ⟨u,sel,_,tr⟩ := focus.here
  apply still tr sig a b
  by_cases done : bstep ctx u = .finished
  · exact Or.inl done
  right
  simp only [LConfig.enabled,hs] at off
  cases ins : (Prog x).step ⟨ctx,main,some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step Out ⟨ctx,main,some bs⟩ = .test gs fl sc at ins
  obtain ⟨g,f,eq,hg⟩ := testCovers ins (show Pick ctx bs n (bstep ctx u) from ⟨u,sel,rfl⟩) done
  refine ⟨g,f,eq,?_⟩; intro p mem
  by_contra! full
  have hit := readyGuard g hg c.queue p mem full 0
  cases he : fireFrom c.queue gs 0 with
  | none => contradiction
  | some _ => simp [he] at off

end EulerianLE.PairParallel

namespace EulerianLE.PairParallel
open PairFrame PairFocus PairCell BranchProgress
variable {d : ℕ} {i j : Fin d} {seen : Prop} {n N : ℕ}

private abbrev CodeT (d : ℕ) := Code d (Store d)
private def setResult (s : Store d) := {s with result := .nonLeader}
private def decideEnd : CodeT d := .get fun ctx => if ctx.store.term then .set setResult .halt else .done
private def afterJoin : CodeT d := .set afterRelay decideEnd
private def makeBranches : CodeT d := .get fun ctx => .par (ctx.store.pi.map relayBranch) afterJoin
private def freshCtx (x : ChunkIO d) : Env d := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
private def Zero {x : ChunkIO d} (c : LConfig (Prog x)) := ∀ p, c.sent p = 0 ∧ c.consumed p = 0

private inductive After : St d → ℕ → Prop where
  | join : After [.code afterJoin] 4
  | decide : After [.code decideEnd] 3
  | set : After [.code (.set setResult .halt)] 2
  | halt : After [.code .halt] 1
  | done : After [.code .done] 2
  | empty : After [] 1

inductive Shape (i j : Fin d) (seen : Prop) (n : ℕ) {x : ChunkIO d} (c : LConfig (Prog x)) : ℕ → Prop where
  | asleep (hs : c.status = .asleep) (zero : Zero c) : Shape i j seen n c 0
  | start (hs : c.status = .running (Prog x).init) (zero : Zero c) : Shape i j seen n c (17*x.2.length+9)
  | reset (hs : c.status = .running ⟨freshCtx x,[.code (.resetCounters makeBranches)],none⟩) (zero : Zero c) :
      Shape i j seen n c (17*x.2.length+8)
  | get (hs : c.status = .running ⟨freshCtx x,[.code makeBranches],none⟩) (zero : Zero c) :
      Shape i j seen n c (17*x.2.length+7)
  | fork (hs : c.status = .running ⟨freshCtx x,[.code (.par (x.2.map relayBranch) afterJoin)],none⟩) (zero : Zero c) :
      Shape i j seen n c (17*x.2.length+6)
  | par (ctx bs) {m} (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩)
      (watch : Watching i j seen n ctx bs c) (fuel : Capacity bs m) : Shape i j seen n c (m+5)
  | after (ctx stk) {m} (hs : c.status = .running ⟨ctx,stk,none⟩) (code : After stk m) (fin : Paid i j seen c) :
      Shape i j seen n c m
  | completed (o) (hs : c.status = .completed o) (fin : Paid i j seen c) : Shape i j seen n c 0

variable {x : ChunkIO d} {c z : LConfig (Prog x)}

theorem op (hp : IsPairing x.2) (sel : x.2[n]? = some (i,j)) (ne : i ≠ j)
    (inv : Shape i j seen n c N) (step : c.opStep = some z) (record : Record i j seen z) :
    ∃ m < N, Shape i j seen n z m := by
  cases inv with
  | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at step
  | start hs zero | reset hs zero | get hs zero =>
    rw [LConfig.opStep,hs] at step; change some _ = some z at step; cases Option.some.inj step
    first | exact ⟨_,Nat.lt_succ_self _,.reset rfl zero⟩ | exact ⟨_,Nat.lt_succ_self _,.get rfl zero⟩ | exact ⟨_,Nat.lt_succ_self _,.fork rfl zero⟩
  | fork hs zero =>
    rw [LConfig.opStep,hs] at step; change some _ = some z at step; cases Option.some.inj step
    refine ⟨_,Nat.lt_succ_self _,Shape.par _ _ rfl ⟨?_,PairFocus.initial hp sel ne zero⟩ (BranchProgress.initial _)⟩
    exact funext fun p => (zero p).1.symm
  | par ctx bs hs watch cap =>
    rcases PairParallel.advance ne hs watch cap step record with ⟨w,eq,fin⟩|⟨m,lt,w,b,eq,watch',cap'⟩
    · exact ⟨4,by omega,.after _ _ eq .join fin⟩
    · exact ⟨m+5,by omega,.par _ _ eq watch' cap'⟩
  | after ctx stk hs code fin =>
    cases code with
    | decide =>
      rw [LConfig.opStep,hs] at step; change some _ = some z at step; cases Option.some.inj step
      refine ⟨2,by decide,.after _ _ rfl ?_ fin⟩
      cases ht : ctx.store.term <;> simp [decideEnd,ht] <;> first | exact .set | exact .done
    | join | set | done | halt | empty =>
      rw [LConfig.opStep,hs] at step; change some _ = some z at step; cases Option.some.inj step
      first | exact ⟨3,by decide,.after _ _ rfl .decide fin⟩ | exact ⟨1,by decide,.after _ _ rfl .halt fin⟩ |
        exact ⟨1,by decide,.after _ _ rfl .empty fin⟩ | exact ⟨0,by decide,.completed _ rfl fin⟩

theorem stable (hp : IsPairing x.2) (sel : x.2[n]? = some (i,j)) (ne : i ≠ j)
    (inv : Shape i j seen n c N) (step : LStep _ c z) (record : Record i j seen z) : ∃ m, Shape i j seen n z m := by
  cases step with
  | wake hw => cases inv with
    | asleep _ zero => exact ⟨_,.start rfl zero⟩
    | _ => simp_all
  | deliver p _ => cases inv with
    | asleep hs zero => exact ⟨_,.asleep hs zero⟩
    | start hs zero => exact ⟨_,.start hs zero⟩
    | reset hs zero => exact ⟨_,.reset hs zero⟩
    | get hs zero => exact ⟨_,.get hs zero⟩
    | fork hs zero => exact ⟨_,.fork hs zero⟩
    | par ctx bs hs w fuel => exact ⟨_,.par ctx bs hs ⟨w.1,PairFocus.push w.2 p⟩ fuel⟩
    | after ctx stk hs code fin => exact ⟨_,.after ctx stk hs code fin⟩
    | completed o hs fin => exact ⟨_,.completed o hs fin⟩
  | op _ e => obtain ⟨m,_,h⟩ := op hp sel ne inv e record; exact ⟨m,h⟩

theorem bounds (inv : Shape i j seen n c N) (l : c.consumed i ≤ 2) (r : c.consumed j ≤ 2) :
    c.sent j ≤ c.consumed i ∧ c.sent i ≤ c.consumed j := by
  cases inv with
  | asleep _ z | start _ z | reset _ z | get _ z | fork _ z => simp [(z i).1,(z j).1]
  | par _ _ _ w _ => obtain ⟨_,_,_,tr⟩ := w.2.here; exact PairCell.safe tr l r
  | after _ _ _ _ fin | completed _ _ fin => obtain ⟨a,b,f,g,_⟩ := fin l r; omega

theorem quiet (inv : Shape i j seen n c N) (awake : c.status ≠ .asleep) (off : c.enabled = false)
    (a : c.queue i + c.consumed i ≤ 2) (b : c.queue j + c.consumed j ≤ 2) :
    c.queue i + c.consumed i = c.sent j ∧ c.queue j + c.consumed j = c.sent i ∧ (c.sent i = 2 → c.sent j = 2 → seen) := by
  cases inv with
  | asleep hs _ => contradiction
  | start hs _ | reset hs _ | get hs _ | fork hs _ => rw [LConfig.enabled,hs] at off; contradiction
  | par _ _ hs w _ => exact settled hs w off a b
  | after _ _ _ _ fin | completed _ _ fin =>
    obtain ⟨u,v,w,z,yes⟩ := fin (by omega) (by omega); exact ⟨by omega,by omega,fun _ _ => yes⟩

end EulerianLE.PairParallel
namespace EulerianLE.PairEvaluation
open PairParallel PairProjection PairScript LocalHistory
variable {d : ℕ} {P : NodeProg d (ChunkIO d)}
abbrev Hist (P : NodeProg d (ChunkIO d)) := ℕ → (Fin d → ℕ) → LConfig P

structure Execution (f : Hist P) : Prop where
  init : f 0 (fun _ => 0) = LConfig.init P
  next : ∀ t a, ∃ b, f (t+1) b = f t a ∨ LStep P (f t a) (f (t+1) b)
  go : ∀ t a, (f t a).enabled = true → ∃ b, (f t a).opStep = some (f (t+1) b)
  awake : ∃ t, ∀ u, t ≤ u → ∀ a, (f u a).status ≠ .asleep
  vals : ∀ t a, (f t a).sent = (f t 0).sent ∧ (f t a).consumed = (f t 0).consumed ∧ (f t a).queue = (f t 0).queue

structure Result (i j : Fin d) (seen : Prop) (f : Hist P) : Prop where
  safe : ∀ t, (f t 0).consumed i ≤ 2 → (f t 0).consumed j ≤ 2 →
    (f t 0).sent j ≤ (f t 0).consumed i ∧ (f t 0).sent i ≤ (f t 0).consumed j
  later : ∀ t, ∃ u, t ≤ u ∧ ((f u 0).queue i + (f u 0).consumed i ≤ 2 →
    (f u 0).queue j + (f u 0).consumed j ≤ 2 →
    (f u 0).queue i + (f u 0).consumed i = (f u 0).sent j ∧
    (f u 0).queue j + (f u 0).consumed j = (f u 0).sent i ∧
    ((f u 0).sent i = 2 → (f u 0).sent j = 2 → seen))

theorem evaluate {x : ChunkIO d} {i j : Fin d} {seen : Prop} {f : Hist P} (ex : Execution f)
    (hp : IsPairing x.2) (mem : (i,j) ∈ x.2) (ne : i ≠ j) {code : Code d (Store d)}
    (text : P = code.prog (Store.fresh x) Out) (relay : code = chunkCode d .relay)
    (post : ∀ t a st, (f t a).status = .running st →
      ∀ w : RunState d (Store d), HEq st w → Posted i j w.ctx → seen) : Result i j seen f := by
  subst code; subst P
  obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp mem
  have sel : x.2[n]? = some (i,j) := by simp [lt,eq]
  have recd (t a) : Record i j seen (f t a) := fun st h => post t a _ h st HEq.rfl
  have reach (t) : ∃ a N, Shape i j seen n (f t a) N := by
    induction t with
    | zero => refine ⟨fun _ => 0,0,?_⟩; rw [ex.init]; exact .asleep rfl (fun _ => ⟨rfl,rfl⟩)
    | succ t ih =>
      obtain ⟨a,N,inv⟩ := ih; obtain ⟨b,same|step⟩ := ex.next t a
      · exact ⟨b,N,same.symm ▸ inv⟩
      · exact ⟨b,stable hp sel ne inv step (recd _ _)⟩
  have settle (N t a) (inv : Shape i j seen n (f t a) N) :
      ∃ u b M, t ≤ u ∧ Shape i j seen n (f u b) M ∧ (f u b).enabled = false := by
    induction N using Nat.strong_induction_on generalizing t a with
    | h N ih =>
      cases en : (f t a).enabled with
      | false => exact ⟨t,a,N,le_rfl,inv,en⟩
      | true =>
        obtain ⟨b,step⟩ := ex.go t a en
        obtain ⟨M,less,inv'⟩ := op hp sel ne inv step (recd _ _)
        obtain ⟨u,w,K,le,hu⟩ := ih M less (t+1) b inv'
        exact ⟨u,w,K,by omega,hu⟩
  constructor
  · intro t; obtain ⟨a,_,inv⟩ := reach t; obtain ⟨s,r,_⟩ := ex.vals t a
    simpa only [s,r] using bounds inv
  · intro t; obtain ⟨w,awake⟩ := ex.awake
    obtain ⟨a,N,inv⟩ := reach (max t w)
    obtain ⟨u,b,_,le,inv',off⟩ := settle N _ _ inv
    obtain ⟨s,r,q⟩ := ex.vals u b
    refine ⟨u,by omega,?_⟩
    simpa only [s,r,q] using quiet inv' (awake u (by omega) b) off

variable {G : Network} {A : ∀ v, NodeProg (G.deg v) (CIO G v)} {tag : Tag A}

theorem execution (ρ : Run A tag) (fair : IsFair ρ) (v : G.V) : Execution (fun t a => view (ρ.cfg t) v a) := by
  constructor
  · rw [ρ.start]; rfl
  · intro t a; have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; exact ⟨a,Or.inl (by rw [h.1])⟩
    | some e => rw [he] at h; exact transition v e h a
  · intro t a en
    have h := ρ.next t; rw [SchedulerGate.nextOp ρ t v ((LocalHistory.viewEnabled _ _ a).symm.trans en)] at h
    exact operation v h a
  · obtain ⟨t,awake⟩ := fair.1 v
    refine ⟨t,?_⟩; intro u tu a hu; apply awake
    exact (FairFIFO.asleepIff ρ t v).mpr fun k kt => (FairFIFO.asleepIff ρ u v).mp hu k (by omega)
  · exact fun _ _ => ⟨rfl,rfl,rfl⟩

end EulerianLE.PairEvaluation
namespace EulerianLE.TrailWire

variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}

open scoped Classical

private theorem transitStep {c z : Config G P} {e} (hs : c.step tag e = some z) (p : G.Port) :
    (z.transit p).length + c.sent (G.link p) + (if e = .deliver p then 1 else 0) =
      (c.transit p).length + z.sent (G.link p) ∧
    (e = .deliver p → c.transit p ≠ []) := by
  classical
  cases e with
  | wake v =>
    simp only [Config.step] at hs; repeat' split at hs
    all_goals first | contradiction | (cases hs; simp)
  | deliver q =>
    cases ht : c.transit q with
    | nil => simp [Config.step,ht] at hs
    | cons a tl =>
      by_cases quiet : c.Quiet
      · simp [Config.step,ht,quiet] at hs; subst z
        by_cases eq : p = q
        · subst q; simp [ht]; omega
        · simp [Function.update,eq,Ne.symm eq]
      · simp [Config.step,ht,quiet] at hs
  | op v =>
    cases st : c.status v with
    | asleep | completed => simp [Config.step,st] at hs
    | running s =>
      cases hi : (P v).step s with
      | send i n =>
        simp [Config.step,st,hi] at hs; subst z
        by_cases hp : p = G.link ⟨v,i⟩
        · subst p; simp [G.link_involutive ⟨v,i⟩]; omega
        · have hq : G.link p ≠ ⟨v,i⟩ := by
            intro he; exact hp ((G.link_involutive p).symm.trans (congrArg G.link he))
          simp [Function.update,hp,hq]
      | tau | complete | test =>
        simp only [Config.step,st,hi] at hs; repeat' split at hs
        all_goals first | contradiction | (cases hs; simp)

theorem wire (ρ : Run P tag) (p : G.Port) (t : ℕ) :
    (ρ.cfg t).delivered p + ((ρ.cfg t).transit p).length = (ρ.cfg t).sent (G.link p) := by
  simpa [Config.delivered, Nat.add_comm ((ρ.cfg t).queue p).length] using PulseAccounting.ledger ρ t p

theorem lag (ρ : Run P tag) (p : G.Port) (t : ℕ) :
    (ρ.cfg t).delivered p ≤ (ρ.cfg (t+1)).delivered p ∧
    (ρ.cfg (t+1)).delivered p ≤ (ρ.cfg t).sent (G.link p) ∧
    (ρ.ev t = some (.deliver p) → (ρ.cfg t).delivered p < (ρ.cfg (t+1)).delivered p) := by
  have a := wire ρ p t
  have b := wire ρ p (t+1)
  have h := ρ.next t
  cases he : ρ.ev t with
  | none => rw [he] at h; rw [h.1]; simp; omega
  | some e =>
    rw [he] at h
    obtain ⟨eq,ne⟩ := transitStep h p
    by_cases hd : e = .deliver p
    · have : 0 < ((ρ.cfg t).transit p).length := List.length_pos_iff.mpr (ne hd)
      rw [if_pos hd] at eq; omega
    · rw [if_neg hd] at eq; simp only [Option.some.injEq,hd,false_implies,and_true]; omega

theorem mono (ρ : Run P tag) (p : G.Port) : Monotone fun t => (ρ.cfg t).delivered p :=
  monotone_nat_of_le_succ fun t => (lag ρ p t).1

theorem arrive (ρ : Run P tag) (fair : IsFair ρ) (p : G.Port) (t : ℕ) :
    ∃ u, (ρ.cfg t).sent (G.link p) ≤ (ρ.cfg u).delivered p := by
  suffices ∀ k, k ≤ (ρ.cfg t).sent (G.link p) → ∃ u, t ≤ u ∧ k ≤ (ρ.cfg u).delivered p by
    obtain ⟨u,_,hu⟩ := this _ le_rfl; exact ⟨u,hu⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨t,le_rfl,Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨u,tu,hk'⟩ := ih (by omega)
    by_cases full : k+1 ≤ (ρ.cfg u).delivered p
    · exact ⟨u,tu,full⟩
    have bal := wire ρ p u
    have sent := QuietExit.sentMono ρ tu (G.link p)
    have ne : (ρ.cfg u).transit p ≠ [] := List.length_pos_iff.mp (by omega)
    obtain ⟨v,uv,ev⟩ := fair.2 u p ne
    exact ⟨v+1,by omega,Nat.succ_le_of_lt (lt_of_le_of_lt (hk'.trans (mono ρ p uv)) ((lag ρ p v).2.2 ev))⟩

end EulerianLE.TrailWire

namespace EulerianLE.TrailTransfer

variable {G : Network} {pp : ∀ v, Pairs (G.deg v)} {nr : G.V → Bool}

inductive Route (pp : ∀ v, Pairs (G.deg v)) (nr : G.V → Bool) : G.Port → G.Port → List G.Port → Prop
  | edge (p) : Route pp nr p (G.link p) []
  | relay {p q y ys} : G.link p = y → nr y.1 = false → Route pp nr (partner pp y) q ys →
      Route pp nr p q (y :: ys)

theorem route {n : ℕ} {p q : G.Port} {ys} (h : trailAux nr pp n (G.link p) = (ys,some q)) :
    Route pp nr p q ys := by
  induction n generalizing p ys with
  | zero => simp [trailAux] at h
  | succ n ih =>
    rw [trailAux] at h
    split at h
    · cases h; exact .edge _
    · rename_i hn
      cases he : trailAux nr pp n (G.link (partner pp (G.link p))) with
      | mk zs z =>
        rw [he] at h; cases h
        exact .relay rfl (Bool.eq_false_iff.mpr hn) (ih he)

variable {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}
variable (ρ : Run P tag)

abbrev S (p : G.Port) (t : ℕ) := (ρ.cfg t).sent p
abbrev D (p : G.Port) (t : ℕ) := (ρ.cfg t).delivered p
abbrev C (p : G.Port) (t : ℕ) := (ρ.cfg t).consumed p

def Covers (f g : ℕ → ℕ) : Prop := ∀ t, ∃ u, f t ≤ g u

theorem Covers.trans {f g h : ℕ → ℕ} (a : Covers f g) (b : Covers g h) : Covers f h := by
  intro t; obtain ⟨u,hu⟩ := a t; obtain ⟨v,hv⟩ := b u; exact ⟨v,hu.trans hv⟩

/-- The pair contract only talks about traffic at the two ports of this pair. -/
structure PairLaw (a b : G.Port) : Prop where
  safe : ∀ t, C ρ a t ≤ 2 → C ρ b t ≤ 2 → S ρ b t ≤ C ρ a t ∧ S ρ a t ≤ C ρ b t
  live : (∀ t, D ρ a t ≤ 2 ∧ D ρ b t ≤ 2) → Covers (D ρ a) (S ρ b) ∧ Covers (D ρ b) (S ρ a)

variable {p q : G.Port} {ys : List G.Port}

theorem cut (path : Route pp nr p q ys) (t : ℕ) (fwd : ForwardsAway ρ pp ys t) :
    S ρ (G.link q) t ≤ S ρ p t ∧ S ρ (G.link p) t ≤ S ρ q t ∧
    ∀ y ∈ ys, S ρ (G.link y) t ≤ S ρ p t ∧ S ρ (G.link (partner pp y)) t ≤ S ρ q t := by
  have wire (z : G.Port) : C ρ z t ≤ S ρ (G.link z) t := by
    have := PulseAccounting.ledger ρ t z; unfold C S; omega
  induction path with
  | edge p => simp [G.link_involutive p]
  | @relay p q y ys link _ _ ih =>
    subst y
    obtain ⟨left,right,inner⟩ := ih (fun z hz => fwd z (List.mem_cons_of_mem _ hz))
    obtain ⟨a,b⟩ := fwd _ List.mem_cons_self
    have l := a.trans (wire (G.link p)); rw [G.link_involutive] at l
    refine ⟨left.trans l,b.trans ((wire _).trans right),?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · rw [G.link_involutive]; exact ⟨le_rfl,right⟩
    · exact ⟨(inner z mem).1.trans l,(inner z mem).2⟩

theorem bounded (path : Route pp nr p q ys) (localLaw : ∀ y ∈ ys, PairLaw ρ y (partner pp y))
    (t : ℕ) (left : S ρ p t ≤ 2) (right : S ρ q t ≤ 2) : ForwardsAway ρ pp ys t := by
  induction t with
  | zero => intro y hy; rw [ρ.start]; exact ⟨le_rfl,le_rfl⟩
  | succ t ih =>
    have prev := ih ((QuietExit.sentMono ρ (Nat.le_succ t) p).trans left)
      ((QuietExit.sentMono ρ (Nat.le_succ t) q).trans right)
    intro y hy
    have h := (cut ρ path t prev).2.2 y hy
    have past (z : G.Port) : C ρ z (t+1) ≤ S ρ (G.link z) t :=
      (Nat.le_add_left _ _).trans (TrailWire.lag ρ z t).2.1
    exact (localLaw y hy).safe _ ((past y).trans (h.1.trans ((QuietExit.sentMono ρ (Nat.le_succ t) p).trans left)))
      ((past _).trans (h.2.trans ((QuietExit.sentMono ρ (Nat.le_succ t) q).trans right)))

private theorem through (fair : IsFair ρ) (path : Route pp nr p q ys)
    (progress : ∀ y ∈ ys, Covers (D ρ y) (S ρ (partner pp y)) ∧ Covers (D ρ (partner pp y)) (S ρ y)) :
    Covers (S ρ p) (D ρ q) ∧ Covers (S ρ q) (D ρ p) ∧
    ∀ y ∈ ys, Covers (S ρ p) (S ρ (partner pp y)) ∧ Covers (S ρ q) (S ρ y) := by
  have edge (z : G.Port) : Covers (S ρ (G.link z)) (D ρ z) := TrailWire.arrive ρ fair z
  have rev (z : G.Port) : Covers (S ρ z) (D ρ (G.link z)) := by
    have h := edge (G.link z); rwa [G.link_involutive] at h
  induction path with
  | edge p => exact ⟨rev p,edge p,by simp⟩
  | @relay p q y ys link _ _ ih =>
    subst y
    obtain ⟨left,right,inner⟩ := ih (fun z hz => progress z (List.mem_cons_of_mem _ hz))
    obtain ⟨a,b⟩ := progress _ List.mem_cons_self
    have l := (rev p).trans a
    have r := right.trans b
    refine ⟨l.trans left,r.trans (edge p),?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · exact ⟨l,r⟩
    · exact ⟨l.trans (inner z mem).1,(inner z mem).2⟩

theorem transfer (fair : IsFair ρ) (path : Route pp nr p q ys)
    (law : ∀ y ∈ ys, PairLaw ρ y (partner pp y)) :
    (∀ t, S ρ p t ≤ 2 → S ρ q t ≤ 2 → ForwardsAway ρ pp ys t ∧ D ρ q t ≤ S ρ p t ∧ D ρ p t ≤ S ρ q t) ∧
    ((∀ t, S ρ p t ≤ 2 ∧ S ρ q t ≤ 2) → ActsAsEdge ρ pp p q ys ∧
     ((∃ t, S ρ p t = 2 ∧ S ρ q t = 2) → ∀ y ∈ ys, ∃ t, ∀ u, t ≤ u →
        C ρ y u = 2 ∧ S ρ (partner pp y) u = 2 ∧ C ρ (partner pp y) u = 2 ∧ S ρ y u = 2)) := by
  have wire (z : G.Port) (t : ℕ) : D ρ z t ≤ S ρ (G.link z) t := by
    have := TrailWire.wire ρ z t; unfold D S; omega
  have safe (t : ℕ) (l : S ρ p t ≤ 2) (r : S ρ q t ≤ 2) := bounded ρ path law t l r
  have ends (t : ℕ) (l : S ρ p t ≤ 2) (r : S ρ q t ≤ 2) : D ρ q t ≤ S ρ p t ∧ D ρ p t ≤ S ρ q t := by
    have h := cut ρ path t (safe t l r); exact ⟨(wire _ _).trans h.1,(wire _ _).trans h.2.1⟩
  refine ⟨fun t l r => ⟨safe t l r,ends t l r⟩,?_⟩
  intro cap
  have fwd t := safe t (cap t).1 (cap t).2
  have inputs (y) (hy : y ∈ ys) (t) : D ρ y t ≤ 2 ∧ D ρ (partner pp y) t ≤ 2 := by
    have h := (cut ρ path t (fwd t)).2.2 y hy
    exact ⟨(wire _ _).trans (h.1.trans (cap t).1),(wire _ _).trans (h.2.trans (cap t).2)⟩
  obtain ⟨a,b,mid⟩ := through ρ fair path (fun y hy => (law y hy).live (inputs y hy))
  refine ⟨⟨a,b,fun t => ends t (cap t).1 (cap t).2,fwd⟩,?_⟩
  rintro ⟨t,l,r⟩ y hy
  obtain ⟨u,hu⟩ := (mid y hy).1 t
  obtain ⟨v,hv⟩ := (mid y hy).2 t
  rw [l] at hu; rw [r] at hv
  refine ⟨max u v,?_⟩
  intro s hs
  have lo := hu.trans (QuietExit.sentMono ρ (show u ≤ s by omega) (partner pp y))
  have ro := hv.trans (QuietExit.sentMono ρ (show v ≤ s by omega) y)
  obtain ⟨li,ri⟩ := inputs y hy s
  obtain ⟨lf,rf⟩ := fwd s y hy
  unfold D Config.delivered at li ri; unfold C S; omega

end EulerianLE.TrailTransfer

namespace EulerianLE.PairBridge
open TrailTransfer PairEvaluation LocalHistory
variable {d : ℕ}

private theorem paired (xs : Pairs d) (i : Fin d) (nd : (xs.flatMap fun a => [a.1,a.2]).Nodup)
    (mem : i ∈ xs.flatMap fun a => [a.1,a.2]) :
    ∃ j, otherEnd xs i = some j ∧ i ≠ j ∧ ((i,j) ∈ xs ∨ (j,i) ∈ xs) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨u,v⟩ := a
    change (u::v::xs.flatMap fun a => [a.1,a.2]).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    by_cases l : u=i
    · subst u; exact ⟨v,by simp [otherEnd,List.findSome?],nd.1.1,Or.inl List.mem_cons_self⟩
    by_cases r : v=i
    · subst v; exact ⟨u,by simp [otherEnd,List.findSome?,l],Ne.symm l,Or.inr List.mem_cons_self⟩
    obtain ⟨j,hit,ne,e⟩ := ih nd.2.2 (by simpa [Ne.symm l,Ne.symm r] using mem)
    exact ⟨j,by simpa [otherEnd,List.findSome?,l,r] using hit,ne,
      e.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩

variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
variable (ρ : Run ((roundAlg G ids r).progs x) (stdTag _))

def Output (p : G.Port) : Prop := ∃ t st, roundStoreAt ρ p.1 t = some st ∧ st.qout p.2 = some (.one false)

def Contract (p q : G.Port) : Prop := PairLaw ρ p q ∧
  ((∀ t, D ρ p t ≤ 2 ∧ D ρ q t ≤ 2) → (∃ t, S ρ p t = 2 ∧ S ρ q t = 2) → Output ρ p ∧ Output ρ q)

private theorem flip {p q} (h : Contract ρ p q) : Contract ρ q p := by
  obtain ⟨law,res⟩ := h
  refine ⟨⟨fun t a b => (law.safe t b a).symm,fun lim => (law.live (fun t => (lim t).symm)).symm⟩,?_⟩
  rintro lim ⟨t,a,b⟩; exact (res (fun t => (lim t).symm) ⟨t,b,a⟩).symm

private theorem branch (fair : IsFair ρ) (hx : ValidConfig G ids r x) (v : G.V)
    (relay : ¬ NonRelay G ids r v) {i j : Fin (G.deg v)} (mem : (i,j) ∈ (x v).2) (ne : i ≠ j) :
    Contract ρ ⟨v,i⟩ ⟨v,j⟩ := by
  let p : G.Port := ⟨v,i⟩; let q : G.Port := ⟨v,j⟩
  have kind : chunkKind r (ids v) = .relay := by unfold NonRelay at relay; unfold chunkKind; split_ifs <;> first | rfl | omega
  have result : PairEvaluation.Result i j (Output ρ p ∧ Output ρ q) (fun t a => view (ρ.cfg t) v a) := by
    refine evaluate (execution ρ fair v) (hx.1 v) mem ne (code := chunkCode _ (chunkKind r (ids v))) rfl (by rw [kind]) ?_
    intro t a st hs w hw ok
    have eq : (st : RunState (G.deg v) (Store (G.deg v))) = w := eq_of_heq hw; subst w
    change (ρ.cfg t).status v = .running st at hs
    have out : roundStoreAt ρ v t = some (st : RunState (G.deg v) (Store (G.deg v))).ctx.store := by
      simp [roundStoreAt,hs]
    exact ⟨⟨t,_,out,ok.1⟩,⟨t,_,out,ok.2⟩⟩
  have reach (lim : ∀ t, D ρ p t ≤ 2 ∧ D ρ q t ≤ 2) (t : ℕ) :
      ∃ u, t ≤ u ∧ D ρ p u = S ρ q u ∧ D ρ q u = S ρ p u ∧
        (S ρ p u = 2 → S ρ q u = 2 → Output ρ p ∧ Output ρ q) := by
    obtain ⟨u,tu,h⟩ := result.later t; exact ⟨u,tu,h (lim u).1 (lim u).2⟩
  refine ⟨⟨result.safe,?_⟩,?_⟩
  · intro lim; constructor <;> intro t <;> obtain ⟨u,tu,a,b,_⟩ := reach lim t
    · exact ⟨u,(TrailWire.mono ρ p tu).trans a.le⟩
    · exact ⟨u,(TrailWire.mono ρ q tu).trans b.le⟩
  · rintro lim ⟨t,a,b⟩
    obtain ⟨u,tu,l,w,h⟩ := reach lim t
    have hp : S ρ p t ≤ S ρ p u := QuietExit.sentMono ρ tu p
    have hq : S ρ q t ≤ S ρ q u := QuietExit.sentMono ρ tu q
    exact h (le_antisymm (w.ge.trans (lim u).2) (a.ge.trans hp))
      (le_antisymm (l.ge.trans (lim u).1) (b.ge.trans hq))

theorem onPath (fair : IsFair ρ) (hx : ValidConfig G ids r x) {p q ys}
    (path : Route (pairsOf G x) (fun u => decide (NonRelay G ids r u)) p q ys) :
    ∀ y ∈ ys, Contract ρ y (partner (pairsOf G x) y) := by
  induction path with
  | edge => simp
  | @relay p q y ys _ nr _ ih =>
    intro z hz; rcases List.mem_cons.mp hz with first | tail
    · subst z; obtain ⟨v,i⟩ := y
      have hp := hx.1 v
      have mem := hp.mem_iff.mpr (List.mem_finRange i)
      obtain ⟨j,hit,ne,edge⟩ := paired (x v).2 i (hp.nodup_iff.mpr (List.nodup_finRange _)) mem
      have nrv : ¬ NonRelay G ids r v := of_decide_eq_false nr
      have mate : partner (pairsOf G x) (⟨v,i⟩ : G.Port) = ⟨v,j⟩ := by simp [partner,pairsOf,hit]
      rw [mate]
      rcases edge with a|a
      · exact branch ρ fair hx v nrv a ne
      · exact flip ρ (branch ρ fair hx v nrv a ne.symm)
    · exact ih z tail

end EulerianLE.PairBridge

namespace EulerianLE.PairBridge
open TrailTransfer

theorem edgeLaw (G : Network) (hG : G.IsEulerian) (ids : G.V → ℕ) (hid : Function.Injective ids)
    (r : ℕ) (hr : 1 ≤ r) (x : ∀ u, CIO G u) (hx : ValidConfig G ids r x)
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (hρ : IsFair ρ)
    (p q : G.Port) (hp : NonRelay G ids r p.1)
    (hq : succPort ids r (pairsOf G x) p = some q) :
    (∀ t, (ρ.cfg t).sent p ≤ 2 → (ρ.cfg t).sent q ≤ 2 →
      ForwardsAway ρ (pairsOf G x) (relayTrail ids r (pairsOf G x) p).1 t ∧
      (ρ.cfg t).delivered q ≤ (ρ.cfg t).sent p ∧ (ρ.cfg t).delivered p ≤ (ρ.cfg t).sent q) ∧
    ((∀ t, (ρ.cfg t).sent p ≤ 2 ∧ (ρ.cfg t).sent q ≤ 2) →
      ActsAsEdge ρ (pairsOf G x) p q (relayTrail ids r (pairsOf G x) p).1) ∧
    ((∀ t, (ρ.cfg t).sent p ≤ 2 ∧ (ρ.cfg t).sent q ≤ 2) →
      (∃ t, (ρ.cfg t).sent p = 2 ∧ (ρ.cfg t).sent q = 2) →
      ∀ y ∈ (relayTrail ids r (pairsOf G x) p).1,
        (∃ t, ∀ t', t ≤ t' →
          (ρ.cfg t').consumed y = 2 ∧ (ρ.cfg t').sent (partner (pairsOf G x) y) = 2 ∧
          (ρ.cfg t').consumed (partner (pairsOf G x) y) = 2 ∧ (ρ.cfg t').sent y = 2) ∧
        ∃ t st, roundStoreAt ρ y.1 t = some st ∧ st.qout y.2 = some (.one false)) := by
  let pp := pairsOf G x
  let ys := (relayTrail ids r pp p).1
  have trail : relayTrail ids r pp p = (ys,some q) :=
    Prod.ext rfl hq
  have path : Route pp (fun u => decide (NonRelay G ids r u)) p q ys := route trail
  have law := onPath ρ hρ hx path
  obtain ⟨safe,progress⟩ := transfer ρ hρ path (fun y hy => (law y hy).1)
  refine ⟨safe,fun cap => (progress cap).1,?_⟩
  intro cap full y hy
  obtain ⟨t,stable⟩ := (progress cap).2 full y hy
  refine ⟨⟨t,stable⟩,?_⟩
  have lim (u : ℕ) : D ρ y u ≤ 2 ∧ D ρ (partner pp y) u ≤ 2 := by
    have fwd := (safe u (cap u).1 (cap u).2).1
    have h := (cut ρ path u fwd).2.2 y hy
    have wire (a : G.Port) : D ρ a u ≤ S ρ (G.link a) u := by
      have := TrailWire.wire ρ a u; unfold D S; omega
    exact ⟨(wire _).trans (h.1.trans (cap u).1),(wire _).trans (h.2.trans (cap u).2)⟩
  obtain ⟨_,l,_,r'⟩ := stable t le_rfl
  exact ((law y hy).2 lim ⟨t,r',l⟩).1

end EulerianLE.PairBridge

namespace EulerianLE.TrailMate
open Function
variable {G : Network} {pp : ∀ v, Pairs (G.deg v)} {ids : G.V → ℕ} {r : ℕ}

private theorem both {d : ℕ} (xs : Pairs d) (i : Fin d) (nd : (xs.flatMap fun a => [a.1,a.2]).Nodup)
    (mem : i ∈ xs.flatMap fun a => [a.1,a.2]) :
    ∃ j, i ≠ j ∧ otherEnd xs i = some j ∧ otherEnd xs j = some i ∧ j ∈ xs.flatMap fun a => [a.1,a.2] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨u,v⟩ := a
    change (u :: v :: xs.flatMap fun a => [a.1,a.2]).Nodup at nd
    change i ∈ u :: v :: xs.flatMap fun a => [a.1,a.2] at mem
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    by_cases h : u = i
    · subst i; exact ⟨v,nd.1.1,by simp [otherEnd,List.findSome?],by simp [otherEnd,List.findSome?,nd.1.1],by simp⟩
    by_cases e : v = i
    · subst i; exact ⟨u,Ne.symm h,by simp [otherEnd,List.findSome?,h],by simp [otherEnd,List.findSome?],by simp⟩
    obtain ⟨j,ne,left,right,hj⟩ := ih nd.2.2 (by simpa [Ne.symm h,Ne.symm e] using mem)
    have uj : u ≠ j := by rintro rfl; exact nd.1.2 hj
    have vj : v ≠ j := by rintro rfl; exact nd.2.1 hj
    exact ⟨j,ne,by simpa [otherEnd,List.findSome?,h,e] using left,
      by simpa [otherEnd,List.findSome?,uj,vj] using right,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)⟩

theorem mate (hp : ∀ v, IsPairing (pp v)) (p : G.Port) :
    partner pp p ≠ p ∧ partner pp (partner pp p) = p := by
  obtain ⟨v,i⟩ := p
  obtain ⟨j,ne,h,k,_⟩ := both (pp v) i ((hp v).nodup_iff.mpr (List.nodup_finRange _))
    ((hp v).mem_iff.mpr (List.mem_finRange i))
  have first : partner pp ⟨v,i⟩ = ⟨v,j⟩ := by simp [partner,h]
  rw [first]; exact ⟨by simp [Ne.symm ne],by simp [partner,k]⟩

def walk (pp : ∀ v, Pairs (G.deg v)) (y : G.Port) := G.link (partner pp y)

private theorem back (hp : ∀ v, IsPairing (pp v)) (y : G.Port) :
    walk pp (G.link (walk pp y)) = G.link y := by
  unfold walk; rw [G.link_involutive,(mate hp y).2]

/-- A path back to its own starting port would have a fixed port of either
the link or the internal pairing at its middle. -/
theorem distinct (hp : ∀ v, IsPairing (pp v)) (n : ℕ) (p : G.Port) :
    (walk pp)^[n] (G.link p) ≠ p := by
  match n with
  | 0 => exact G.link_ne p
  | 1 =>
    intro eq; change G.link (partner pp (G.link p)) = p at eq
    exact (mate hp (G.link p)).1 ((G.link_involutive _).symm.trans (congrArg G.link eq))
  | n+2 =>
    intro eq; rw [iterate_succ_apply,iterate_succ_apply'] at eq
    have rev := back hp ((walk pp)^[n] (walk pp (G.link p)))
    rw [eq] at rev
    exact distinct hp n (partner pp (G.link p)) (G.link_involutive.injective rev.symm)
termination_by n

private theorem rev (hp : ∀ v, IsPairing (pp v)) (n : ℕ) (x : G.Port) :
    (walk pp)^[n] (G.link ((walk pp)^[n] x)) = G.link x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply (walk pp) n,iterate_succ_apply' (walk pp) n x,back hp,ih]

private theorem stop {nr : G.V → Bool} {n k : ℕ} {y : G.Port} (lt : k < n)
    (last : nr ((walk pp)^[k] y).1 = true) (earlier : ∀ i < k, nr ((walk pp)^[i] y).1 = false) :
    (trailAux nr pp n y).2 = some ((walk pp)^[k] y) := by
  induction k generalizing n y with
  | zero => cases n with
    | zero => omega
    | succ n => simp [trailAux,show nr y.1 = true from last]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : nr y.1 = false := earlier 0 (by omega)
      rw [trailAux,if_neg (by simp [h]),iterate_succ_apply]
      apply ih (by omega)
      · rwa [iterate_succ_apply] at last
      · intro i hi; exact earlier (i+1) (by omega)

theorem successor (hp : ∀ v, IsPairing (pp v)) (p : G.Port) (start : NonRelay G ids r p.1) :
    ∃ q, succPort ids r pp p = some q ∧ NonRelay G ids r q.1 ∧ q ≠ p ∧ succPort ids r pp q = some p := by
  classical
  let f := walk pp
  let y := G.link p
  let nr := fun v => decide (NonRelay G ids r v)
  have inj : Injective f := G.link_involutive.injective.comp (show Involutive (partner pp) from fun z => (mate hp z).2).injective
  have hit : ∃ k, k < Fintype.card G.Port ∧ nr (f^[k] y).1 = true := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts y)).ne'
    have eq := isPeriodicPt_minimalPeriod f y
    change f^[minimalPeriod f y] y = y at eq
    rw [hk,iterate_succ_apply'] at eq
    have last : partner pp (f^[k] y) = p := G.link_involutive.injective eq
    have v : (f^[k] y).1 = p.1 := by
      have h := congrArg Sigma.fst last
      unfold partner at h; split at h <;> exact h
    have bound : minimalPeriod f y ≤ Fintype.card G.Port := minimalPeriod_le_card
    exact ⟨k,by omega,by rw [v]; exact decide_eq_true start⟩
  let k := Nat.find hit
  obtain ⟨lt,last⟩ := Nat.find_spec hit
  have early (i) (hi : i < k) : nr (f^[i] y).1 = false :=
    Bool.eq_false_iff.mpr fun e => Nat.find_min hit hi ⟨lt_trans hi lt,e⟩
  let q := f^[k] y
  have endpt : f^[k] (G.link q) = p := (rev hp k y).trans (G.link_involutive p)
  refine ⟨q,stop (nr := nr) (pp := pp) (y := y) lt last early,of_decide_eq_true last,distinct hp k p,?_⟩
  have old (i) (hi : i < k) : nr (f^[i] (G.link q)).1 = false := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    have cut : q = f^[i] (f (f^[j] y)) := by
      change f^[k] y = _; rw [hj,iterate_add_apply,iterate_succ_apply]
    rw [cut,show f^[i] (G.link (f^[i] (f (f^[j] y)))) = G.link (f (f^[j] y)) from rev hp i _]
    have step : G.link (f (f^[j] y)) = partner pp (f^[j] y) := G.link_involutive _
    rw [step]; unfold partner; split <;> exact early j (by omega)
  have ret : nr (f^[k] (G.link q)).1 = true := by rw [endpt]; exact decide_eq_true start
  exact (stop (pp := pp) (nr := nr) (k := k) (y := G.link q) lt ret old).trans (congrArg some endpt)

end EulerianLE.TrailMate

namespace EulerianLE.ProbeMap
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {pp : ∀ v, Pairs (G.deg v)} {u : G.V}

structure Describes (ids : G.V → ℕ) (r : ℕ) (pp : ∀ v, Pairs (G.deg v)) (u : G.V) (m : Fin (G.deg u) → Fin (G.deg u)) : Prop where
  inv : Function.Involutive m
  fixed : ∀ i, m i = i ↔ SuccCounting ids r pp ⟨u,i⟩
  edge : ∀ i j, succPort ids r pp ⟨u,i⟩ = some ⟨u,j⟩ ↔ m i = j ∧ i ≠ j

theorem existsMap (hp : ∀ v, IsPairing (pp v)) (hid : Function.Injective ids) (hu : ids u + 1 = r) :
    ∃ m, Describes ids r pp u m := by
  have choice (i : Fin (G.deg u)) : ∃ j : Fin (G.deg u),
      (i = j ∧ SuccCounting ids r pp ⟨u,i⟩) ∨
      (i ≠ j ∧ succPort ids r pp ⟨u,i⟩ = some ⟨u,j⟩ ∧ succPort ids r pp ⟨u,j⟩ = some ⟨u,i⟩) := by
    obtain ⟨⟨v,j⟩,hit,last,ne,back⟩ := TrailMate.successor (ids := ids) (r := r) hp (⟨u,i⟩ : G.Port) hu.ge
    change r ≤ ids v + 1 at last
    by_cases h : r ≤ ids v
    · exact ⟨i,Or.inl ⟨rfl,_,hit,h⟩⟩
    have eq : v = u := hid (by omega); subst v
    exact ⟨j,Or.inr ⟨by rintro rfl; contradiction,hit,back⟩⟩
  choose m hm using choice
  have noCount (i j : Fin (G.deg u)) (hit : succPort ids r pp ⟨u,i⟩ = some ⟨u,j⟩) : ¬ SuccCounting ids r pp ⟨u,i⟩ := by
    rintro ⟨q,hq,le⟩; rw [hit] at hq; cases hq; change r ≤ ids u at le; omega
  have edge (i j) : succPort ids r pp ⟨u,i⟩ = some ⟨u,j⟩ ↔ m i = j ∧ i ≠ j := by
    rcases hm i with ⟨self,c⟩ | ⟨ne,hit,_⟩
    · exact ⟨fun h => (noCount i j h c).elim,fun h => (h.2 (self.trans h.1)).elim⟩
    · constructor
      · intro h; rw [hit] at h; have eq : m i = j := by simpa using h
        exact ⟨eq,eq ▸ ne⟩
      · rintro ⟨rfl,_⟩; exact hit
  refine ⟨m,?_,?_,edge⟩
  · intro i; rcases hm i with ⟨self,_⟩ | ⟨_,_,back⟩
    · exact (congrArg m self.symm).trans self.symm
    · exact ((edge _ _).mp back).1
  · intro i; rcases hm i with ⟨self,c⟩|⟨ne,hit,_⟩
    · exact iff_of_true self.symm c
    · exact iff_of_false (Ne.symm ne) (noCount _ _ hit)

end EulerianLE.ProbeMap
namespace EulerianLE.ProbeMark
open CheckProbe
variable {d : ℕ} {m : Fin d → Fin d} {s : Store d}

/-- A fixed point denotes a Counting neighbor. All other ports come in
pairs joined by relay paths back to the Check node. -/
structure Correct (m : Fin d → Fin d) (s : Store d) : Prop where
  fresh : ∀ p, s.pcls p = .unclassified → s.probed p = false ∧ s.pcls (m p) = .unclassified
  known : ∀ p, s.pcls p ≠ .unclassified →
    (s.pcls p = .counting ↔ m p = p) ∧ (m p = p → s.probed p = true) ∧
    (m p ≠ p → s.probed p ≠ s.probed (m p))
  arcs : ∀ p q, (p,q) ∈ s.W ↔ m p = q ∧ s.probed p = true ∧ s.probed q = false

theorem start (m : Fin d → Fin d) (x : ChunkIO d) : Correct m (Store.fresh x) := by
  constructor <;> simp [Store.fresh]

theorem step (inv : Function.Involutive m) (ok : Correct m s) (i : Fin d) (hi : s.pcls i = .unclassified) :
    Correct m (mark s i (m i)) := by
  obtain ⟨pi,hj⟩ := ok.fresh i hi
  have pj := (ok.fresh _ hj).1
  have rev (p : Fin d) : m p = i ↔ p = m i := by
    constructor
    · intro h; exact (inv p).symm.trans (congrArg m h)
    · rintro rfl; exact inv i
  have fwd (p : Fin d) : m p = m i ↔ p = i := inv.injective.eq_iff
  by_cases self : m i = i
  · simp only [mark,if_pos self]
    have away (p : Fin d) (h : p ≠ i) : m p ≠ i := fun e => h (((rev p).mp e).trans self)
    constructor
    · intro p hp; by_cases eq : p = i
      · simp [eq] at hp
      · simp [eq] at hp; simpa [eq,away p eq] using ok.fresh p hp
    · intro p hp; by_cases eq : p = i
      · subst p; simp [self]
      · simp [eq] at hp; simpa [eq,away p eq] using ok.known p hp
    · intro p q; rw [ok.arcs]
      by_cases eq : p=i
      · subst p; by_cases h : q=i
        · subst q; simp [self,pi]
        · simp [pi,self,h,Ne.symm h]
      · by_cases h : q=i
        · subst q; simp [away p eq]
        · simp [eq,h]
  · simp only [mark,if_neg self]
    constructor
    · intro p hp
      by_cases e : p=i
      · simp [e,Ne.symm self] at hp
      by_cases f : p=m i
      · simp [f] at hp
      have u : m p ≠ i := mt (rev p).mp f
      have v : m p ≠ m i := mt (fwd p).mp e
      simp [e,f] at hp; simpa [e,f,u,v] using ok.fresh p hp
    · intro p hp
      by_cases e : p=i
      · subst p; simp [Ne.symm self,self,pj]
      by_cases f : p=m i
      · subst p; simp [inv i,Ne.symm self,self,pj]
      have u : m p ≠ i := mt (rev p).mp f
      simp [e,f] at hp; simpa [e,f,u] using ok.known p hp
    · intro p q; simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq,ok.arcs]
      by_cases e : p=i
      · subst p; by_cases h : q=m i
        · subst q; simp [self,pj]
        · simp [pi,Ne.symm h,h]
      · by_cases h : q=i
        · subst q; by_cases f : p=m i
          · subst p; simp [pj,self]
          · have u : m p ≠ i := mt (rev p).mp f; simp [u,e]
        · simp [e,h]

theorem nodup {σ ρ} (ledger : Ledger s σ ρ) : s.W.Nodup := by
  have aux (xs : Pairs d) (nd : (ends xs).Nodup) : xs.Nodup := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      change (a.1 :: a.2 :: ends xs).Nodup at nd
      obtain ⟨no,_,tl⟩ := (show a.1 ∉ a.2 :: ends xs ∧ a.2 ∉ ends xs ∧ (ends xs).Nodup by simpa only [List.nodup_cons] using nd)
      exact List.nodup_cons.mpr ⟨fun h => no (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,h,by simp⟩)),ih tl⟩
  exact aux _ ledger.disjoint

end EulerianLE.ProbeMark

namespace EulerianLE.CounterResponse
open ChunkParallel PairEvaluation
variable {d : ℕ}

private abbrev C := Code d (Store d)
private abbrev Stk (d : ℕ) := List (Frame d (Store d))
private inductive Line | send₀ | wait₁ | take₁ | send₁ | wait₂ | take₂ | done | exit
private def stk (i : Fin d) : Line → Stk d
  | .send₀ => [.code (.send i (.recv i 1 (.send i (.recv i 1 .done))))]
  | .wait₁ => [.code (.recv i 1 (.send i (.recv i 1 .done)))]
  | .take₁ => [.code (takeN i 1 (.send i (.recv i 1 .done)))]
  | .send₁ => [.code (.send i (.recv i 1 .done))]
  | .wait₂ => [.code (.recv i 1 .done)]
  | .take₂ => [.code (takeN i 1 .done)]
  | .done => [.code .done]
  | .exit => []
private def ns : Line → ℕ
  | .send₀ => 0
  | .wait₁ | .take₁ | .send₁ => 1
  | _ => 2
private def nc : Line → ℕ
  | .send₀ | .wait₁ | .take₁ => 0
  | .send₁ | .wait₂ | .take₂ => 1
  | _ => 2
private def no : Line → ℕ
  | .send₀ | .wait₁ => 0
  | .take₁ | .send₁ | .wait₂ => 1
  | _ => 2

private structure Tracks (bs : List (Stk d)) (ls : Fin d → Line) : Prop where
  len : bs.length = d
  pos : ∀ i : Fin d, bs[i.val]? = some (stk i (ls i))

private theorem replace {bs : List (Stk d)} {ls} (h : Tracks bs ls) (i : Fin d) (l : Line) :
    Tracks (bs.set i.val (stk i l)) (Function.update ls i l) := by
  refine ⟨by simpa using h.len,?_⟩; intro j
  by_cases h' : j = i
  · subst j; simp [h.len,i.isLt]
  · have hv : j.val ≠ i.val := fun eq => h' (Fin.ext eq)
    simp [Ne.symm hv,Function.update_of_ne h',h.pos]

private theorem picked {bs : List (Stk d)} {ls} (h : Tracks bs ls) {ctx j b} (pick : Pick ctx bs j b) :
    ∃ i : Fin d, j = i.val ∧ bstep ctx (stk i (ls i)) = b := by
  obtain ⟨st,hs,hb⟩ := pick
  have idx : j < d := by by_contra! h'; rw [List.getElem?_eq_none (by simpa [h.len] using h')] at hs; contradiction
  let i : Fin d := ⟨j,idx⟩
  exact ⟨i,rfl,by rw [show stk i (ls i) = st from Option.some.inj ((h.pos i).symm.trans hs)]; exact hb⟩

private abbrev Prog (x : ChunkIO d) := chunkProg d .counting x
private def Counters {x : ChunkIO d} (c : LConfig (Prog x)) (ls : Fin d → Line) :=
  ∀ i, c.sent i = ns (ls i) ∧ c.consumed i = nc (ls i) ∧ c.obs i = no (ls i)

private theorem ctSend {x : ChunkIO d} (c : LConfig (Prog x)) {ls : Fin d → Line}
    (ct : Counters c ls) (i : Fin d) (l : Line)
    (hh : ns l = ns (ls i) + 1 ∧ nc l = nc (ls i) ∧ no l = no (ls i)) (st : (Prog x).State) :
    Counters (x := x) {c with status := .running st, sent := Function.update c.sent i (c.sent i+1)} (Function.update ls i l) := by
  intro j; specialize ct j; by_cases he : j = i
  · subst j; simp [hh.1,hh.2.1,hh.2.2,ct]
  · simpa [Function.update,he] using ct

private theorem ctTest {x : ChunkIO d} (c : LConfig (Prog x)) {ls : Fin d → Line}
    (ct : Counters c ls) (i : Fin d) (l : Line) (g : Guard d) (p : Fin d) (st : (Prog x).State) (sel : p ∈ g.ports)
    (same : g.ports = {i}) (need : g.need = 1)
    (hh : ns l = ns (ls i) ∧ nc l = nc (ls i) + (if g.take then 1 else 0) ∧ no l = max (no (ls i)) (nc (ls i)+1)) :
    let c' : LConfig (Prog x) := {c with status := .running st, obs := Function.update c.obs p (max (c.obs p) (c.consumed p + max g.need 1))}
    Counters (if g.take then {c' with queue := Function.update c.queue p (c.queue p-1), consumed := Function.update c.consumed p (c.consumed p+1)} else c') (Function.update ls i l) := by
  have he : p = i := by simpa [same] using sel
  subst p; dsimp only; intro j; specialize ct j; by_cases he : j = i
  · subst j; cases ht : g.take <;> simp_all [Function.update]
  · cases ht : g.take <;> simpa [Function.update,he,ht] using ct

private def fork (d : ℕ) : C (d := d) := .par ((List.finRange d).map fun i => .send i (.recv i 1 (.send i (.recv i 1 .done)))) .done

private inductive Shape (x : ChunkIO d) : LConfig (Prog x) → Prop where
  | asleep (c) (hs : c.status = .asleep) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | start (c) (hs : c.status = .running (Prog x).init) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | reset (c) (ctx) (hs : c.status = .running ⟨ctx,[.code (.resetCounters (fork d))],none⟩) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | spawn (c) (ctx) (hs : c.status = .running ⟨ctx,[.code (fork d)],none⟩) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | par (c) (ctx bs ls) (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls) : Shape x c
  | join (c) (ctx) (hs : c.status = .running ⟨ctx,[.code .done],none⟩) (ct : Counters c (fun _ => .exit)) : Shape x c
  | finish (c) (ctx) (hs : c.status = .running ⟨ctx,[],none⟩) (ct : Counters c (fun _ => .exit)) : Shape x c
  | completed (c) (o) (hs : c.status = .completed o) (ct : Counters c (fun _ => .exit)) : Shape x c

private def weight : Line → ℕ
  | .send₀ => 7 | .wait₁ => 6 | .take₁ => 5 | .send₁ => 4 | .wait₂ => 3 | .take₂ => 2 | .done => 1 | .exit => 0
private def remaining (ls : Fin d → Line) := ∑ i, weight (ls i)
private theorem decrease (ls : Fin d → Line) (i : Fin d) (l') (h : weight l' < weight (ls i)) :
    remaining (Function.update ls i l') < remaining ls := by
  apply Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa using h⟩
  by_cases he : j = i
  · subst j; simpa using h.le
  · simp [Function.update,he]

private inductive After (x : ChunkIO d) (n : ℕ) (z : LConfig (Prog x)) : Prop where
  | joined (ctx) (hs : z.status = .running ⟨ctx,[.code .done],none⟩) (ct : Counters z (fun _ => .exit))
  | parallel (ctx bs ls) (hs : z.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls)
      (lt : remaining ls < n) (ct : Counters z ls)

private theorem sendLine (ctx : Ctx d (Store d)) (i : Fin d) (l : Line) {p c' s}
    (h : bstep ctx (stk i l) = .send p c' s) :
    p = i ∧ ∃ l', s = stk i l' ∧ weight l' < weight l ∧ ns l' = ns l + 1 ∧ nc l' = nc l ∧ no l' = no l := by
  cases l <;> simp [bstep,stk,BStep.sendAt,takeN] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  · exact ⟨rfl,.wait₁,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,.wait₂,rfl,by decide,rfl,rfl,rfl⟩

private theorem testLine (ctx : Ctx d (Store d)) (i : Fin d) (l : Line) {g f}
    (h : bstep ctx (stk i l) = .block g f) :
    g.ports = {i} ∧ g.need = 1 ∧ ∃ l', (f i).2 = stk i l' ∧ weight l' < weight l ∧ ns l' = ns l ∧
      nc l' = nc l + (if g.take then 1 else 0) ∧ no l' = max (no l) (nc l+1) := by
  cases l <;> simp [bstep,stk,BStep.sendAt,takeN] at h
  all_goals obtain ⟨rfl,rfl⟩ := h
  · exact ⟨rfl,rfl,.take₁,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,.send₁,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,.take₂,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,.done,rfl,by decide,rfl,rfl,rfl⟩

private theorem parStep {x : ChunkIO d} {c z : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls)
    (step : c.opStep = some z) : After x (remaining ls) z := by
  let st : (Prog x).State := ⟨ctx,[.code .done],some bs⟩
  let out := fun (v : Ctx d (Store d)) => (v.store.result,v.store.pi)
  have instr : Dispatch ctx [.code .done] bs out ((Prog x).step st) := dispatch ..
  change c.status = .running st at hs
  simp only [LConfig.opStep,hs] at step
  generalize hi : (Prog x).step st = ins at instr step
  cases instr with
  | join hempty =>
    simp only [Option.some.injEq] at step; subst z; apply After.joined _ rfl
    intro i; have he := hempty _ (List.mem_of_getElem? (tr.pos i)); specialize ct i
    cases hh : ls i <;> simp [hh,stk] at he; simpa [hh] using ct
  | halt j hp =>
    obtain ⟨i,_,hh⟩ := picked tr hp; cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
  | tau j c' s hp =>
    obtain ⟨i,rfl,hh⟩ := picked tr hp
    cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
    obtain ⟨rfl,rfl⟩ := hh
    simp only [Option.some.injEq] at step; subst z
    apply After.parallel _ _ _ rfl (replace tr i .exit) (decrease ls i _ (by rw [hl]; decide))
    intro a; specialize ct a; by_cases eq : a = i
    · subst a; simpa [Function.update,hl,ns,nc,no] using ct
    · simpa [Function.update,eq] using ct
  | send j p c' s hp =>
    obtain ⟨i,rfl,hh⟩ := picked tr hp; obtain ⟨rfl,l',rfl,lt,hn⟩ := sendLine _ _ _ hh
    simp only [Option.some.injEq] at step; subst z
    exact After.parallel _ _ _ rfl (replace tr _ l') (decrease _ _ _ lt) (ctSend c ct _ l' hn _)
  | test gs sc _ success =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at step
    | some v =>
      obtain ⟨n,g,p⟩ := v; obtain ⟨mem,j,f,hp,hsc⟩ := success _ _ _ _ hf
      obtain ⟨i,rfl,hh⟩ := picked tr hp; obtain ⟨ports,need,l',hs',lt,counts⟩ := testLine _ _ _ hh
      have eq : p = i := by simpa [ports] using mem
      subst p
      have next := ctTest c ct i l' g i (sc n i) mem ports need counts
      rw [hs'] at hsc
      cases ht : g.take <;> simp [hf,ht] at step <;> subst z <;>
        apply After.parallel _ _ _ (congrArg Status.running hsc) (replace tr _ l') (decrease _ _ _ lt) _
      all_goals first | exact replace tr _ l' | simpa [ht] using next

private theorem initialTracks : Tracks (((List.finRange d).map fun i => Code.send i (.recv i 1 (.send i (.recv i 1 .done)))).map (fun b => [Frame.code b])) (fun _ => .send₀) := by
  constructor
  · simp
  · intro i; simp [stk,i.isLt]

private theorem stable {x : ChunkIO d} {c z : LConfig (Prog x)} (inv : Shape x c) (h : LStep _ c z) : Shape x z := by
  cases h with
  | wake hw =>
    cases inv with
    | asleep _ ct => exact Shape.start _ rfl ct
    | _ => simp_all
  | deliver i _ =>
    cases inv with
    | asleep hs ct => exact Shape.asleep _ hs ct
    | start hs ct => exact Shape.start _ hs ct
    | reset ctx hs ct => exact Shape.reset _ ctx hs ct
    | spawn ctx hs ct => exact Shape.spawn _ ctx hs ct
    | par ctx bs ls hs tr ct => exact Shape.par _ ctx bs ls hs tr ct
    | join ctx hs ct => exact Shape.join _ ctx hs ct
    | finish ctx hs ct => exact Shape.finish _ ctx hs ct
    | completed o hs ct => exact Shape.completed _ o hs ct
  | op _ op =>
    cases inv with
    | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
    | start hs ct =>
      simp only [LConfig.opStep,hs] at op
      change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.reset _ _ rfl ct
    | reset ctx hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.spawn _ _ rfl ct
    | spawn ctx hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.par _ _ _ _ rfl initialTracks ct
    | par _ _ _ hs tr ct =>
      cases parStep hs tr ct op with
      | joined ctx hs ct => exact Shape.join _ ctx hs ct
      | parallel ctx bs ls hs tr _ ct => exact Shape.par _ ctx bs ls hs tr ct
    | join _ hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.finish _ _ rfl ct
    | finish _ hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.completed _ _ rfl ct

/-- Counting can send a second pulse only after the first receive. At a
disabled, awake node the first delivery is already enough to force it. -/
structure Profile {P : NodeProg d (ChunkIO d)} (f : Hist P) : Prop where
  bounded : ∀ t i, (f t 0).sent i ≤ 2 ∧ ((f t 0).sent i = 2 → 0 < (f t 0).consumed i)
  answers : ∀ t, ∃ u, t ≤ u ∧ ∀ i, 0 < (f u 0).queue i + (f u 0).consumed i → (f u 0).sent i = 2

private theorem liveLine {x : ChunkIO d} {c : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls)
    (off : c.enabled = false) (i : Fin d) (input : 0 < c.queue i + c.consumed i) : c.sent i = 2 := by
  simp only [LConfig.enabled,hs] at off
  cases ins : (Prog x).step ⟨ctx,[.code .done],some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step PairParallel.Out ⟨ctx,[.code .done],some bs⟩ = .test gs fl sc at ins
  obtain ⟨hsent,hcons,_⟩ := ct i
  by_contra fail
  have early : ls i = .send₀ ∨ ls i = .wait₁ ∨ ls i = .take₁ ∨ ls i = .send₁ := by
    cases l : ls i <;> simp_all [ns]
  have active : bstep ctx (stk i (ls i)) ≠ .finished := by
    rcases early with a|a|a|a <;> simp [a,stk,bstep,BStep.sendAt,takeN]
  obtain ⟨g,f,eq,hg⟩ := testCovers ins (show Pick ctx bs i.val (bstep ctx (stk i (ls i))) from ⟨_,tr.pos i,rfl⟩) active
  obtain ⟨ports,need,_⟩ := testLine _ _ _ eq
  have hq : 0 < c.queue i := by
    rcases early with a|a|a|a <;> simp [a,stk,bstep,BStep.sendAt,takeN,nc] at eq hcons <;> omega
  have hit := readyGuard g hg c.queue i (by simp [ports]) (by rw [need]; omega) 0
  cases e : fireFrom c.queue gs 0 with
  | none => contradiction
  | some _ => simp [e] at off

theorem profile {x : ChunkIO d} {P : NodeProg d (ChunkIO d)} {f : Hist P}
    (ex : Execution f) (kind : P = Prog x) : Profile f := by
  subst P
  have reached (t) : ∃ a, Shape x (f t a) := by
    induction t with
    | zero => refine ⟨fun _ => 0,?_⟩; rw [ex.init]; exact .asleep _ rfl (fun _ => ⟨rfl,rfl,rfl⟩)
    | succ t ih =>
      obtain ⟨a,h⟩ := ih; obtain ⟨b,e|step⟩ := ex.next t a
      · exact ⟨b,e.symm ▸ h⟩
      · exact ⟨b,stable h step⟩
  let good (t : ℕ) := ∀ i, 0 < (f t 0).queue i + (f t 0).consumed i → (f t 0).sent i = 2
  have finished (t a) (ct : Counters (x := x) (f t a) (fun _ => .exit)) : good t := by
    intro i _; rw [← (ex.vals t a).1]; exact (ct i).1
  have loop (m : ℕ) (t a ctx bs ls) (eq : remaining ls = m)
      (hs : (f t a).status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters (x := x) (f t a) ls) :
      ∃ u, t ≤ u ∧ good u := by
    induction m using Nat.strong_induction_on generalizing t a ctx bs ls with
    | h m ih =>
      cases en : (f t a).enabled with
      | false =>
        refine ⟨t,le_rfl,?_⟩; obtain ⟨s,r,q⟩ := ex.vals t a
        simpa only [good,s,r,q] using liveLine hs tr ct en
      | true =>
        obtain ⟨b,step⟩ := ex.go t a en
        cases parStep hs tr ct step with
        | joined _ _ ct' => exact ⟨t+1,by omega,finished _ _ ct'⟩
        | parallel ctx' bs' ls' hs' tr' lt ct' =>
          obtain ⟨u,le,h⟩ := ih (remaining ls') (by omega) (t+1) b ctx' bs' ls' rfl hs' tr' ct'
          exact ⟨u,by omega,h⟩
  have spawned (v a ctx) (hs : (f v a).status = .running ⟨ctx,[.code (fork d)],none⟩)
      (ct : Counters (x := x) (f v a) (fun _ => .send₀)) : ∃ u, v ≤ u ∧ good u := by
    obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    have eq := Option.some.inj step
    obtain ⟨u,vu,ok⟩ := loop _ (v+1) b ctx _ _ rfl (by rw [← eq]) initialTracks (by rw [← eq]; exact ct)
    exact ⟨u,by omega,ok⟩
  have reset (v a ctx) (hs : (f v a).status = .running ⟨ctx,[.code (.resetCounters (fork d))],none⟩)
      (ct : Counters (x := x) (f v a) (fun _ => .send₀)) : ∃ u, v ≤ u ∧ good u := by
    obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    have eq := Option.some.inj step
    have next : ∃ z, (f (v+1) b).status = .running ⟨z,[.code (fork d)],none⟩ := by rw [← eq]; exact ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := next
    obtain ⟨u,vu,ok⟩ := spawned (v+1) b z hz (by rw [← eq]; exact ct)
    exact ⟨u,by omega,ok⟩
  constructor
  · intro t i; obtain ⟨a,h⟩ := reached t; obtain ⟨s,r,_⟩ := ex.vals t a; rw [← s,← r]
    cases h with
    | par _ _ ls _ _ ct =>
      obtain ⟨hs,hc,_⟩ := ct i; rw [hs,hc]
      cases ls i <;> decide
    | asleep _ ct | start _ ct | reset _ _ ct | spawn _ _ ct | join _ _ ct | finish _ _ ct | completed _ _ ct =>
      obtain ⟨hs,hc,_⟩ := ct i; rw [hs,hc]; simp [ns,nc]
  · intro t; obtain ⟨w,awake⟩ := ex.awake
    suffices ∀ v a, t ≤ v → (f v a).status ≠ .asleep → Shape x (f v a) → ∃ u, t ≤ u ∧ good u by
      obtain ⟨a,h⟩ := reached (max t w); exact this _ _ (le_max_left _ _) (awake _ (le_max_right _ _) _) h
    intro v a le hw h
    cases h with
    | asleep hs _ => contradiction
    | join _ _ ct | finish _ _ ct | completed _ _ ct => exact ⟨v,le,finished _ _ ct⟩
    | par ctx bs ls hs tr ct =>
      obtain ⟨u,vu,ok⟩ := loop _ v a ctx bs ls rfl hs tr ct; exact ⟨u,le.trans vu,ok⟩
    | spawn ctx hs ct =>
      obtain ⟨u,vu,ok⟩ := spawned v a ctx hs ct; exact ⟨u,le.trans vu,ok⟩
    | reset ctx hs ct =>
      obtain ⟨u,vu,ok⟩ := reset v a ctx hs ct; exact ⟨u,le.trans vu,ok⟩
    | start hs ct =>
      obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
      rw [LConfig.opStep,hs] at step; change some _ = some _ at step
      have eq := Option.some.inj step
      have next : ∃ z, (f (v+1) b).status = .running ⟨z,[.code (.resetCounters (fork d))],none⟩ := by
        rw [← eq]; exact ⟨_,rfl⟩
      obtain ⟨z,hz⟩ := next
      obtain ⟨u,vu,ok⟩ := reset (v+1) b z hz (by rw [← eq]; exact ct)
      exact ⟨u,by omega,ok⟩

end EulerianLE.CounterResponse

namespace EulerianLE.ProbeSignal
open PairEvaluation CounterResponse ProbeMap LocalHistory
variable {d : ℕ} {P : NodeProg d (ChunkIO d)}

structure Signals (m : Fin d → Fin d) (f : Hist P) : Prop where
  grows : ∀ {t u}, t ≤ u → ∀ p, (f t 0).sent p ≤ (f u 0).sent p
  heard : ∀ t, (∀ p, (f t 0).sent p ≤ 2) → ∀ j,
    2 ≤ (f t 0).queue j + (f t 0).consumed j → 0 < (f t 0).sent (m j)
  reply : (∀ t p, (f t 0).sent p ≤ 2) → ∀ t i, (f t 0).sent i = 2 →
    ∃ u, t ≤ u ∧ 2 ≤ (f u 0).queue (m i) + (f u 0).consumed (m i)

variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _))

private theorem counts (fair : IsFair ρ) (hr : 1 ≤ r) (v : G.V) (hv : r ≤ ids v) :
    Profile (fun t a => view (ρ.cfg t) v a) := by
  have kind : chunkKind r (ids v) = .counting := by simp [chunkKind,hv,show r ≠ 0 by omega]
  apply profile (x := x v) (execution ρ fair v)
  change chunkProg (G.deg v) (chunkKind r (ids v)) (x v) = chunkProg _ .counting _
  rw [kind]

theorem signals (hG : G.IsEulerian) (hid : Function.Injective ids) (hr : 1 ≤ r) (hx : ValidConfig G ids r x)
    (fair : IsFair ρ) {u : G.V} (hu : ids u + 1 = r) {m} (desc : Describes ids r (pairsOf G x) u m) :
    Signals m (fun t a => view (ρ.cfg t) u a) := by
  have law (p : Fin (G.deg u)) := PairBridge.edgeLaw G hG ids hid r hr x hx ρ fair ⟨u,p⟩
  constructor
  · intro t w le p; exact QuietExit.sentMono ρ le ⟨u,p⟩
  · intro t limit j hear
    change 2 ≤ (ρ.cfg t).delivered ⟨u,j⟩ at hear
    change 0 < (ρ.cfg t).sent ⟨u,m j⟩
    by_cases fixed : m j = j
    · rw [fixed]
      obtain ⟨⟨v,i⟩,hit,count⟩ := (desc.fixed j).mp fixed
      have prof := counts ρ fair hr v count
      have bound : (ρ.cfg t).sent ⟨v,i⟩ ≤ 2 ∧ ((ρ.cfg t).sent ⟨v,i⟩ = 2 → 0 < (ρ.cfg t).consumed ⟨v,i⟩) := prof.bounded t i
      obtain ⟨_,there,back⟩ := (law j ⟨v,i⟩ hu.ge hit).1 t (limit j) bound.1
      have twice := le_antisymm bound.1 (hear.trans back)
      exact lt_of_lt_of_le (bound.2 twice) ((Nat.le_add_left _ _).trans there)
    · have hit := (desc.edge j (m j)).mpr ⟨rfl,Ne.symm fixed⟩
      have upper := ((law j ⟨u,m j⟩ hu.ge hit).1 t (limit j) (limit (m j))).2.2
      exact lt_of_lt_of_le (by decide : 0 < 2) (hear.trans upper)
  · intro limit t i sent
    change (ρ.cfg t).sent ⟨u,i⟩ = 2 at sent
    suffices ∃ w, 2 ≤ (ρ.cfg w).delivered ⟨u,m i⟩ by
      obtain ⟨w,h⟩ := this
      exact ⟨max t w,le_max_left _ _,h.trans (TrailWire.mono ρ _ (le_max_right _ _))⟩
    by_cases fixed : m i = i
    · rw [fixed]
      obtain ⟨⟨v,j⟩,hit,count⟩ := (desc.fixed i).mp fixed
      have prof := counts ρ fair hr v count
      have edge := (law i ⟨v,j⟩ hu.ge hit).2.1 fun w => ⟨limit w i,(prof.bounded w j).1⟩
      obtain ⟨w,arrived⟩ := edge.1 t
      rw [sent] at arrived
      obtain ⟨k,le,reply⟩ := prof.answers w
      have pos : 0 < (ρ.cfg k).delivered ⟨v,j⟩ := lt_of_lt_of_le (by decide : 0 < 2)
        (arrived.trans (TrailWire.mono ρ _ le))
      have out : (ρ.cfg k).sent ⟨v,j⟩ = 2 := reply j pos
      obtain ⟨z,hz⟩ := edge.2.1 k
      exact ⟨z,out.ge.trans hz⟩
    · have hit := (desc.edge i (m i)).mpr ⟨rfl,Ne.symm fixed⟩
      have edge := (law i ⟨u,m i⟩ hu.ge hit).2.1 fun w => ⟨limit w i,limit w (m i)⟩
      obtain ⟨w,hw⟩ := edge.1 t; exact ⟨w,sent.ge.trans hw⟩

end EulerianLE.ProbeSignal

namespace EulerianLE.ProbeClock
open PairEvaluation PairFrame
variable {d : ℕ} {x : ChunkIO d}
abbrev Prog (x : ChunkIO d) := chunkProg d .check x
abbrev PC (x : ChunkIO d) := Hist (Prog x)

structure Clock (f : PC x) : Prop extends Execution f where
  status : ∀ t a, (f t a).status = (f t 0).status

structure At (f : PC x) (t : ℕ) (c : Env d) (s : St d) : Prop where
  run : (f t 0).status = .running ⟨c,s,none⟩
  sent : (f t 0).sent = c.sig
  used : (f t 0).consumed = c.rho

variable {f : PC x} {t : ℕ} {c w : Env d} {s z : St d}

theorem tau (clk : Clock f) (atC : At f t c s)
    (ins : RunState.step PairParallel.Out ⟨c,s,none⟩ = .tau ⟨w,z,none⟩)
    (sig : w.sig = c.sig) (rho : w.rho = c.rho) : At f (t+1) w z := by
  change (Prog x).step ⟨c,s,none⟩ = .tau ⟨w,z,none⟩ at ins
  obtain ⟨b,step⟩ := clk.go t 0 (by simp [LConfig.enabled,atC.run,ins])
  simp only [LConfig.opStep,atC.run,ins,Option.some.injEq] at step
  obtain ⟨a,r,_⟩ := clk.vals (t+1) b
  constructor
  · rw [← clk.status _ b,← step]
  · rw [← a,← step]; exact atC.sent.trans sig.symm
  · rw [← r,← step]; exact atC.used.trans rho.symm

def sendCtx (c : Env d) (i : Fin d) : Env d := {c with sig := Function.update c.sig i (c.sig i+1)}
def takeCtx (c : Env d) (i : Fin d) : Env d := {c with rho := Function.update c.rho i (c.rho i+1)}

theorem send (clk : Clock f) {i k} (atC : At f t c (.code (.send i k)::s)) :
    At f (t+1) (sendCtx c i) (.code k::s) := by
  obtain ⟨b,step⟩ := clk.go t 0 (by rw [LConfig.enabled,atC.run]; rfl)
  rw [LConfig.opStep,atC.run] at step
  change some ({f t 0 with status := .running ⟨sendCtx c i,.code k::s,none⟩, sent := Function.update (f t 0).sent i ((f t 0).sent i+1)} : LConfig (Prog x)) = some (f (t+1) b) at step
  have eq := Option.some.inj step; obtain ⟨a,r,_⟩ := clk.vals (t+1) b
  constructor
  · rw [← clk.status _ b,← eq]
  · rw [← a,← eq]; simp [sendCtx,atC.sent]
  · rw [← r,← eq]; exact atC.used

private theorem one (i : Fin d) (n : ℕ) (b : Bool) (q : Fin d → ℕ) (pos : max n 1 ≤ q i) :
    (Guard.mk n {i} b).select q = some i := by
  unfold Guard.select
  cases h : (List.finRange d).find? (fun p => decide (p ∈ ({i} : Finset _)) && decide (max n 1 ≤ q p)) with
  | none => have no := List.find?_eq_none.mp h i (List.mem_finRange i); simp [pos] at no
  | some p => have ok := List.find?_some h; simp at ok; rw [ok.1]

theorem peek (clk : Clock f) (atC : At f t c s) {g : Guard d} {sc : ℕ → Fin d → RunState d (Store d)} {p}
    (ins : RunState.step PairParallel.Out ⟨c,s,none⟩ = .test [g] none sc)
    (sel : g.select (f t 0).queue = some p) (keep : g.take = false) (next : sc 0 p = ⟨c,z,none⟩) :
    At f (t+1) c z ∧ (f (t+1) 0).queue = (f t 0).queue := by
  change (Prog x).step ⟨c,s,none⟩ = .test [g] none sc at ins
  obtain ⟨b,step⟩ := clk.go t 0 (by simp [LConfig.enabled,atC.run,ins,fireFrom,sel])
  simp only [LConfig.opStep,atC.run,ins,fireFrom,sel,keep,Bool.false_eq_true,↓reduceIte,next,Option.some.injEq] at step
  obtain ⟨a,r,q⟩ := clk.vals (t+1) b
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [← clk.status _ b,← step]
  · rw [← a,← step]; exact atC.sent
  · rw [← r,← step]; exact atC.used
  · rw [← q,← step]

theorem take (clk : Clock f) {p k} (atC : At f t c (.code (.consumeAt {p} k)::s)) (pos : 1 ≤ (f t 0).queue p) :
    At f (t+1) (takeCtx c p) (.code (k p)::s) ∧ (f (t+1) 0).queue p = (f t 0).queue p - 1 := by
  let sc : ℕ → Fin d → RunState d (Store d) := fun _ i => ⟨takeCtx c i,.code (k i)::s,none⟩
  have ins : (Prog x).step ⟨c,.code (.consumeAt {p} k)::s,none⟩ = .test [⟨1,{p},true⟩] none sc := rfl
  have sel := one p 1 true (f t 0).queue pos
  obtain ⟨b,step⟩ := clk.go t 0 (by simp [LConfig.enabled,atC.run,ins,fireFrom,sel])
  simp only [LConfig.opStep,atC.run,ins,fireFrom,sel,↓reduceIte,Option.some.injEq] at step
  obtain ⟨a,r,q⟩ := clk.vals (t+1) b
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [← clk.status _ b,← step]
  · rw [← a,← step]; exact atC.sent
  · rw [← r,← step]; simp [takeCtx,atC.used]
  · rw [← q,← step]; simp

theorem receive (clk : Clock f) {p k} (atC : At f t c (.code (.recv p 2 k)::s)) (pos : 2 ≤ (f t 0).queue p) :
    At f (t+3) (takeCtx (takeCtx c p) p) (.code k::s) := by
  let sc : ℕ → Fin d → RunState d (Store d) := fun _ _ => ⟨c,.code (takeN p 2 k)::s,none⟩
  obtain ⟨a,q⟩ := peek clk atC (g := ⟨2,{p},false⟩) (sc := sc) (z := .code (takeN p 2 k)::s) rfl (one p 2 false _ pos) rfl rfl
  have h : 2 ≤ (f (t+1) 0).queue p := by rwa [q]
  obtain ⟨b,q'⟩ := take clk (k := fun _ => takeN p 1 k) a (by omega)
  exact (take clk (k := fun _ => k) b (by omega)).1

end EulerianLE.ProbeClock

namespace EulerianLE.ProbeClock
open PairFrame ProbeSignal CheckProbe ProbeMark
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {t : ℕ} {c : Env d} {s : St d} {m : Fin d → Fin d}

theorem wake (clk : Clock f) : ∃ t, At f t (⟨Store.fresh x,fun _ => 0,fun _ => 0⟩ : Env d) [.code (chunkCode d .check)] := by
  classical
  obtain ⟨w,aw⟩ := clk.awake
  have awake : ∃ t, (f t 0).status ≠ .asleep := ⟨w,aw w le_rfl 0⟩
  let n := Nat.find awake
  have start : (f n 0).status ≠ .asleep := Nat.find_spec awake
  have prev (t) (h : t < n) : (f t 0).status = .asleep := not_not.mp (Nat.find_min awake h)
  have asleep (t) (h : t < n) : (f t 0).sent = 0 ∧ (f t 0).consumed = 0 := by
    induction t with
    | zero => rw [show (0 : Fin d → ℕ) = fun _ => 0 by rfl,clk.init]; exact ⟨rfl,rfl⟩
    | succ t ih =>
      obtain ⟨a,h⟩ := ih (by omega); obtain ⟨b,e⟩ := clk.next t 0; obtain ⟨bs,br,_⟩ := clk.vals (t+1) b
      rw [←bs,←br]; rcases e with same | step
      · rw [same]; exact ⟨a,h⟩
      · generalize eq : f (t+1) b = z at step ⊢
        cases step with
        | wake | deliver => exact ⟨a,h⟩
        | op _ op => simp [LConfig.opStep,prev t (by omega)] at op
  have pos : n ≠ 0 := by
    intro eq; rw [eq,show (0 : Fin d → ℕ) = fun _ => 0 by rfl,clk.init] at start; exact start rfl
  obtain ⟨t,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have old := prev t (by omega); obtain ⟨a,h⟩ := asleep t (by omega)
  rw [eq] at start
  obtain ⟨b,e⟩ := clk.next t 0; obtain ⟨bs,br,_⟩ := clk.vals (t+1) b
  rw [←clk.status _ b] at start
  refine ⟨t+1,?_⟩
  suffices (f (t+1) b).status = .running (Prog x).init ∧ (f (t+1) b).sent = 0 ∧ (f (t+1) b).consumed = 0 by
    rw [clk.status,bs,br] at this; exact ⟨this.1,this.2.1,this.2.2⟩
  rcases e with same|step
  · rw [same] at start; contradiction
  · generalize f (t+1) b = z at start step ⊢
    cases step with
    | wake => exact ⟨rfl,a,h⟩
    | deliver => exact (start old).elim
    | op _ op => simp [LConfig.opStep,old] at op

private theorem frozen (clk : Clock f) {g : Guard d} {sc}
    (a : At f t c s) (ins : RunState.step PairParallel.Out ⟨c,s,none⟩ = .test [g] none sc)
    (blocked : g.select (f t 0).queue = Option.none) : At f (t+1) c s := by
  obtain ⟨b,e⟩ := clk.next t 0; obtain ⟨bs,br,_⟩ := clk.vals (t+1) b
  change (Prog x).step ⟨c,s,none⟩ = .test [g] none sc at ins
  suffices (f (t+1) b).status = (f t 0).status ∧ (f (t+1) b).sent = (f t 0).sent ∧ (f (t+1) b).consumed = (f t 0).consumed by
    rw [clk.status _ b,bs,br] at this; exact ⟨this.1.trans a.run,this.2.1.trans a.sent,this.2.2.trans a.used⟩
  rcases e with same|step
  · rw [same]; exact ⟨rfl,rfl,rfl⟩
  · generalize f (t+1) b = z at step ⊢
    cases step with
    | wake h => rw [a.run] at h; contradiction
    | deliver => exact ⟨rfl,rfl,rfl⟩
    | op _ op => simp [LConfig.opStep,a.run,ins,fireFrom,blocked] at op

theorem freshZero {store : Store d} {σ ρ} (l : Ledger store σ ρ) (p) (h : store.pcls p = .unclassified) :
    σ p = 0 ∧ ρ p = 0 := by
  have ne : p ∉ ends store.W := by rw [l.classified,h]; decide
  have noL : p ∉ store.W.map Prod.fst := by rintro u; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp u; exact ne (List.mem_flatMap.mpr ⟨a,ha,by simp⟩)
  have noR : p ∉ store.W.map Prod.snd := by rintro u; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp u; exact ne (List.mem_flatMap.mpr ⟨a,ha,by simp⟩)
  exact ⟨by simp [l.sent,h,noL],by simp [l.consumed,h,noR]⟩

theorem respond (clk : Clock f) (sig : Signals m f) (inv : Function.Involutive m)
    {base : Store d} {i : Fin d} {k : Fin d → Code d (Store d)} (ok : Correct m base)
    (hi : base.pcls i = .unclassified) (limit : ∀ p, c.sig p ≤ 2) (sent : c.sig i = 2)
    (fresh : ∀ p, base.pcls p = .unclassified → (p ≠ i → c.sig p = 0) ∧ c.rho p = 0)
    (start : At f t c (.code (.waitAt 2 (unclassifiedSet base) k)::s)) :
    ∃ u, At f u c (.code (k (m i))::s) ∧ 2 ≤ (f u 0).queue (m i) := by
  let g : Guard d := ⟨2,unclassifiedSet base,false⟩
  let xs := Frame.code (Code.waitAt 2 (unclassifiedSet base) k)::s
  let sc : ℕ → Fin d → RunState d (Store d) := fun _ p => ⟨c,.code (k p)::s,none⟩
  have ins : RunState.step PairParallel.Out ⟨c,xs,none⟩ = .test [g] none sc := rfl
  have ready : ∃ u p, At f u c xs ∧ g.select (f u 0).queue = some p := by
    by_contra never
    have still (u) (le : t ≤ u) : At f u c xs := by
      induction u,le using Nat.le_induction with
      | base => exact start
      | succ u _ ih =>
        apply frozen clk ih ins
        cases e : g.select (f u 0).queue with
        | none => rfl
        | some p => exact (never ⟨u,p,ih,e⟩).elim
    have cap (u p) : (f u 0).sent p ≤ 2 := by
      rcases le_total t u with tu | ut
      · rw [(still u tu).sent]; exact limit p
      · exact (sig.grows ut p).trans (by rw [start.sent]; exact limit p)
    obtain ⟨u,le,heard⟩ := sig.reply cap t i (by rwa [start.sent])
    have wait := still u le
    have hj := (ok.fresh _ hi).2
    rw [wait.used,(fresh (m i) hj).2,Nat.add_zero] at heard
    cases e : g.select (f u 0).queue with
    | some p => exact never ⟨u,p,wait,e⟩
    | none =>
      have no := List.find?_eq_none.mp e (m i) (List.mem_finRange _)
      simp [g,unclassifiedSet,hj,heard] at no
  obtain ⟨u,p,wait,sel⟩ := ready
  have info := List.find?_some sel
  simp only [Bool.and_eq_true,decide_eq_true_eq] at info
  have hp : base.pcls p = .unclassified := by simpa [g,unclassifiedSet] using info.1
  have q : 2 ≤ (f u 0).queue p := info.2
  have pos := sig.heard u (by rw [wait.sent]; exact limit) p (q.trans (Nat.le_add_right _ _))
  rw [wait.sent] at pos
  have hit : m p = i := by
    by_contra ne; rw [(fresh _ (ok.fresh p hp).2).1 ne] at pos; omega
  have eq : p = m i := (inv p).symm.trans (congrArg m hit)
  subst p
  obtain ⟨next,same⟩ := peek clk wait (z := .code (k (m i))::s) ins sel rfl rfl
  exact ⟨u+1,next,by rwa [same]⟩

end EulerianLE.ProbeClock

namespace EulerianLE.ProbeClock
open PairFrame CheckProbe ProbeSignal ProbeMark
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {t : ℕ} {c : Env d} {m : Fin d → Fin d}

private abbrev C (d : ℕ) := Code d (Store d)
private def finish (i j : Fin d) : C d :=
  if j = i then .set (fun s => {s with pcls := Function.update s.pcls i .counting}) .done
  else .set (fun s => {s with pcls := Function.update (Function.update s.pcls i .nonCounting) j .nonCounting, W := s.W ++ [(i,j)]}) .done
private def waiting (s : Store d) (i : Fin d) : C d :=
  .waitAt 2 (unclassifiedSet s) fun j => .recv j 2 (finish i j)
private def touch (i : Fin d) (s : Store d) := {s with probed := Function.update s.probed i true}
private def tagDone (s : Store d) := {s with probeDone := true}
private def loop (k : C d) : C d :=
  .loop (fun c => (firstUnclassified c.store).isSome) probeIter (.set tagDone k)

private theorem two (clk : Clock f) (signals : Signals m f) (inv : Function.Involutive m)
    (ledger : Ledger c.store c.sig c.rho) (ok : Correct m c.store)
    {k : C d} {i : Fin d} (pick : firstUnclassified c.store = some i)
    (a : At f t c [.code (loop k)]) :
    ∃ u w, At f u w [.code (loop k)] ∧ w.store = mark c.store i (m i) ∧ Ledger w.store w.sig w.rho := by
  have hi : c.store.pcls i = .unclassified := by simpa using List.find?_some pick
  have hj := (ok.fresh _ hi).2
  let tail : St d := [.code (loop k)]
  let pre := Code.set (touch i) (.send i (.send i (waiting c.store i)))
  have a1 : At f (t+1) c (.code probeIter::tail) :=
    tau clk a (by simp [RunState.step,bstep,loop,pick,tail]) rfl rfl
  have a2 : At f (t+2) c (.code pre::tail) :=
    tau clk a1 (by simp [RunState.step,bstep,probeIter,pick]; rfl) rfl rfl
  let w := {c with store := touch i c.store}
  have a3 : At f (t+3) w (.code (.send i (.send i (waiting c.store i)))::tail) := tau clk a2 rfl rfl rfl
  let y := sendCtx (sendCtx w i) i
  have a5 : At f (t+5) y (.code (waiting c.store i)::tail) := send clk (send clk a3)
  have eq : y.sig = Function.update c.sig i (c.sig i+2) := by simp [y,w,sendCtx]
  have sent : y.sig i = 2 := by simp [eq,(freshZero ledger i hi).1]
  have lim (p) : y.sig p ≤ 2 := by
    by_cases e : p = i
    · subst p; exact sent.le
    · rw [eq,Function.update_of_ne e]; exact (atMostTwo ledger p).1
  have old (p) (hp : c.store.pcls p = .unclassified) : (p ≠ i → y.sig p = 0) ∧ y.rho p = 0 := by
    obtain ⟨s,r⟩ := freshZero ledger p hp
    exact ⟨fun ne => by rw [eq,Function.update_of_ne ne,s],r⟩
  obtain ⟨u,wait,pos⟩ := respond clk signals inv (k := fun j => .recv j 2 (finish i j)) ok hi lim sent old a5
  have got := receive clk wait pos
  let z := takeCtx (takeCtx y (m i)) (m i)
  let next := {z with store := mark c.store i (m i)}
  have done : At f (u+4) next (.code .done::tail) := by
    refine tau clk got (w := next) ?_ rfl rfl
    by_cases e : m i = i <;> simp only [finish,e,↓reduceIte,RunState.step,bstep,next,mark,z,takeCtx,y,w,sendCtx,touch]
  refine ⟨u+5,next,tau clk done rfl rfl rfl,rfl,?_⟩
  have recv : z.rho = Function.update c.rho (m i) (c.rho (m i)+2) := by simp [z,takeCtx,y,sendCtx,w]
  change Ledger (mark c.store i (m i)) y.sig z.rho
  rw [eq,recv]; exact advance ledger i (m i) hi hj

private def afterText (d : ℕ) : C d :=
  match chunkCode d .check with
  | .set _ (.set _ (.resetCounters (.loop _ _ (.set _ k)))) => k
  | _ => .done

end EulerianLE.ProbeClock
namespace EulerianLE.GammaReport
open Function CheckProbe CheckCycles
variable {d : ℕ} {M W : Pairs d}

/-- A nonempty set covered internally by both colors contains a whole cycle. -/
def Covers (M : Pairs d) (K : Finset (Fin d)) := ∀ i ∈ K, ∃ j ∈ K, Edge M i j

private def flip (M : Pairs d) (i : Fin d) := (otherEnd M i).getD i

private theorem inv (nm : (ends M).Nodup) : Involutive (flip M) := by
  intro i; unfold flip
  cases e : otherEnd M i with
  | none => simp [e]
  | some j => simp [reverseLookup nm e]

theorem reportIn (nm : (ends M).Nodup) (nw : (ends W).Nodup) {K : Finset (Fin d)}
    (ne : K.Nonempty) (km : Covers M K) (kw : Covers W K) :
    ∃ vs ∈ gammaCycles M W, ∀ i ∈ vs, i ∈ K := by
  let p := K.min' ne
  let f := flip W ∘ flip M
  have inj : Injective f := (inv nw).injective.comp (inv nm).injective
  have trace (n fuel : ℕ) (x : Fin d) (acc : List (Fin d)) (hx : x ∈ K) (ha : ∀ i ∈ acc, i ∈ K)
      (lt : n < fuel) (back : f^[n+1] x = p) :
      ∃ vs, cycleAux M W p fuel x acc = some vs ∧ ∀ i ∈ vs, i ∈ K := by
    induction fuel generalizing n x acc with
    | zero => omega
    | succ fuel ih =>
      obtain ⟨y,hy,e⟩ := km x hx
      obtain ⟨z,hz,g⟩ := kw y hy
      have m := lookup nm e; have w := lookup nw g
      have step : f x = z := by simp [f,flip,m,w]
      have next : ∀ i ∈ y :: x :: acc, i ∈ K := by
        intro i hi; simp only [List.mem_cons] at hi
        rcases hi with rfl|rfl|h; exact hy; exact hx; exact ha i h
      simp only [cycleAux,m,w]
      split
      · exact ⟨_,rfl,next⟩
      · rw [iterate_succ_apply,step] at back
        cases n with
        | zero => exact False.elim (by apply ‹z ≠ p›; exact back)
        | succ n => exact ih n z _ hz next (by omega) back
  have le : minimalPeriod f p ≤ d := by simpa using (minimalPeriod_le_card (f := f) (x := p))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts p)).ne'
  have back : f^[k.succ] p = p := by rw [← hk]; exact isPeriodicPt_minimalPeriod f p
  obtain ⟨vs,hit,sub⟩ := trace k (d+1) p [] (Finset.min'_mem _ ne) (by simp) (by omega) back
  change gammaCycle M W p = some vs at hit
  have least : vs.all (fun q => decide (p ≤ q)) = true :=
    List.all_eq_true.mpr fun q hq => decide_eq_true (Finset.min'_le K q (sub q hq))
  exact ⟨vs,List.mem_filterMap.mpr ⟨p,List.mem_finRange _,by simp only [hit,Option.bind_some,least,if_true]⟩,sub⟩

end EulerianLE.GammaReport

namespace EulerianLE.GammaCut
open CheckProbe CheckCycles CheckOrient CheckMerge GammaReport
variable {d : ℕ} {M W : Pairs d}

def Escapes (M W : Pairs d) := ∀ p, ∃ q, Connected M W p q ∧ q ∉ ends W

theorem touches {p} (h : p ∈ ends M) : ∃ q, Edge M p q := by
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h
  simp at hp; rcases hp with rfl|rfl
  · exact ⟨a.2,Or.inl (by simpa using ha)⟩
  · exact ⟨a.1,Or.inr (by simpa using ha)⟩

/-- A component with no free W endpoint must occur in the cycle list. -/
theorem escape (hp : IsPairing M) (nw : (ends W).Nodup) (p : Fin d)
    (out : ∀ vs ∈ gammaCycles M W, p ∉ vs) : ∃ q, Connected M W p q ∧ q ∉ ends W := by
  classical
  by_contra! all
  let K := Finset.univ.filter fun q => Connected M W p q
  have mem (q) : q ∈ K ↔ Connected M W p q := by simp [K]
  have km : Covers M K := by
    intro q hq
    obtain ⟨r,e⟩ := touches (M := M) (hp.mem_iff.mpr (List.mem_finRange q))
    exact ⟨r,(mem _).mpr (((mem _).mp hq).trans (.matchEdge e)),e⟩
  have kw : Covers W K := by
    intro q hq; have path := (mem _).mp hq
    obtain ⟨r,e⟩ := touches (all q path)
    exact ⟨r,(mem _).mpr (path.trans (.arc e)),e⟩
  have nm := hp.nodup_iff.mpr (List.nodup_finRange _)
  obtain ⟨A,ma,sub⟩ := reportIn nm nw ⟨p,(mem _).mpr (.refl _)⟩ km kw
  obtain ⟨s,q,hq⟩ := supportOfMem ma
  exact out A ma ((closed nm nw s ((mem _).mp (sub q hq))).mpr hq)

private theorem outside (hp : IsPairing M) (nw : (ends W).Nodup) {A} (s : Support M W A)
    (free : ∃ p, p ∉ ends W) : ∃ b ∈ M, firstPairWith M (fun i => decide (i ∉ A)) = some b ∧ b.1 ∉ A ∧ b.2 ∉ A := by
  obtain ⟨p,un⟩ := free
  have out : p ∉ A := by intro h; obtain ⟨q,_,e⟩ := s.probed p h; exact un (leftIn e)
  have nm := hp.nodup_iff.mpr (List.nodup_finRange _)
  obtain ⟨q,e⟩ := touches (M := M) (hp.mem_iff.mpr (List.mem_finRange p))
  have oq : q ∉ A := mt (closed nm nw s (.matchEdge e)).mpr out
  have ex : ∃ b ∈ M, b.1 ∉ A := by rcases e with e | e; exact ⟨_,e,out⟩; exact ⟨_,e,oq⟩
  obtain ⟨b,hb,no⟩ := ex
  let pred := fun i => decide (i ∉ A) && M.any (fun a => decide (a.1 = i))
  cases hit : (List.finRange d).find? pred with
  | none =>
    have h := List.find?_eq_none.mp hit b.1 (List.mem_finRange _)
    have any : M.any (fun a => decide (a.1 = b.1)) := List.any_eq_true.mpr ⟨b,hb,by simp⟩
    simp [pred,no,any] at h
  | some i =>
    have h := List.find?_some hit
    simp only [pred,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
    cases sel : M.find? (fun a => decide (a.1 = i)) with
    | none => obtain ⟨w,hw,e⟩ := h.2; have bad := List.find?_eq_none.mp sel w hw; simp [e] at bad
    | some a =>
      have ha := List.mem_of_find?_eq_some sel
      have eq : a.1 = i := by simpa using List.find?_some sel
      have noA : a.1 ∉ A := eq ▸ h.1
      refine ⟨a,ha,?_,noA,?_⟩
      · unfold firstPairWith; change ((List.finRange d).find? pred).bind _ = _; simp [hit,sel]
      · exact mt (closed nm nw s (.matchEdge (Or.inl (by simpa using ha)))).mpr noA

/-- Only the edge on the cycle needs a bypass. The other edge reconnects
through that bypass and the two new edges, even if it lay on a path. -/
private theorem attach (hp : IsPairing M) (nw : (ends W).Nodup) {A} (only : gammaCycles M W = [A])
    {a b : Fin d × Fin d} (ha : a ∈ M) (a1 : a.1 ∈ A) (a2 : a.2 ∈ A) (b1 : b.1 ∉ A) (b2 : b.2 ∉ A) :
    Escapes (splice M a b) W := by
  have nm := hp.nodup_iff.mpr (List.nodup_finRange _)
  have sa := (supportOfMem (M := M) (W := W) (vs := A) (by simp [only])).1
  let R := (M.erase a).erase b
  let N := splice M a b
  have extend {p q} (c : Connected R W p q) : Connected N W p q := by
    apply liftConnected _ c; intro e he; apply Connected.matchEdge; left; exact List.mem_append_left _ he
  have first := extend (reconnect sa nm nw a b ha a1 a2 b1 b2)
  have cross : Connected N W a.1 b.2 := .matchEdge (Or.inl (by simp [N,splice]))
  have other : Connected N W b.1 a.2 := .matchEdge (Or.inl (by simp [N,splice]))
  have second := other.trans (first.symm.trans cross)
  have liftOld {p q} (c : Connected M W p q) : Connected N W p q := by
    apply liftConnected _ c; intro e he
    by_cases ea : e = a
    · subst e; exact first
    by_cases eb : e = b
    · subst e; exact second
    apply extend; apply Connected.matchEdge; left
    exact (List.mem_erase_of_ne eb).mpr ((List.mem_erase_of_ne ea).mpr (by simpa using he))
  intro p
  have reaches : ∃ q, Connected N W p q ∧ q ∉ A := by
    by_cases inside : p ∈ A
    · exact ⟨_,(liftOld (sa.inside p inside a.1 a1)).trans cross,b2⟩
    · exact ⟨p,.refl _,inside⟩
  obtain ⟨q,hq,no⟩ := reaches
  obtain ⟨z,hz,free⟩ := escape hp nw q (by simp [only,no])
  exact ⟨z,hq.trans (liftOld hz),free⟩

theorem final (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup)
    (stop : twoCycles s = false) (free : ∃ p, p ∉ ends s.W) :
    IsPairing (finalSplice s).pi ∧ Escapes (finalSplice s).pi s.W ∧
    finalSplice s = {s with pi := (finalSplice s).pi} := by
  cases h : gammaCycles s.pi s.W with
  | nil => simp only [finalSplice,h]; exact ⟨hp,fun p => escape hp nw p (by simp [h]),trivial⟩
  | cons A rest =>
    cases rest with
    | cons B more => simp [twoCycles,h] at stop
    | nil =>
      have ma : A ∈ gammaCycles s.pi s.W := by simp [h]
      obtain ⟨a,ha,ea,a1,a2⟩ := CheckMerge.choose (hp.nodup_iff.mpr (List.nodup_finRange _)) ma
      obtain ⟨b,hb,eb,b1,b2⟩ := outside hp nw (supportOfMem ma).1 free
      have ne : a ≠ b := by rintro rfl; contradiction
      simp only [finalSplice,h,ea,eb]
      exact ⟨splicePairing hp ha hb ne,attach hp nw h ha a1 a2 b1 b2,trivial⟩

end EulerianLE.GammaCut

namespace EulerianLE.GammaLift
open CheckProbe CheckCycles GammaCut TrailTransfer
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x y : ∀ u, CIO G u}
    {pp qq : ∀ u, Pairs (G.deg u)}

def Away (ids : G.V → ℕ) (r : ℕ) (pp qq : ∀ u, Pairs (G.deg u)) :=
  ∀ v, ids v + 1 ≠ r → qq v = pp v

def Reaches (ids : G.V → ℕ) (r : ℕ) (qq : ∀ u, Pairs (G.deg u)) (p : G.Port) :=
  ∃ q, SameCircuit qq p q ∧ r ≤ ids q.1

private theorem along {p q : G.Port} (h : SameCircuit qq p q) :
    Reaches ids r qq p ↔ Reaches ids r qq q := by
  constructor
  · rintro ⟨z,c,k⟩; exact ⟨z,.trans _ _ _ (.symm _ _ h) c,k⟩
  · rintro ⟨z,c,k⟩; exact ⟨z,.trans _ _ _ h c,k⟩

private theorem oldPair (away : Away ids r pp qq) (p : G.Port) (h : ids p.1 + 1 ≠ r) :
    SameCircuit qq p (partner pp p) := by
  apply Relation.EqvGen.rel; right; unfold partner; rw [away p.1 h]

theorem trail (away : Away ids r pp qq) {p q} (hit : succPort ids r pp p = some q) :
    SameCircuit qq p q := by
  have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
    route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
  clear hit
  generalize (relayTrail ids r pp p).1 = ys at path
  induction path with
  | edge p => exact .rel _ _ (Or.inl rfl)
  | @relay p q z zs link relay _ ih =>
    have ne : ids z.1 + 1 ≠ r := fun h => Bool.false_ne_true (relay.symm.trans (decide_eq_true (show NonRelay G ids r z.1 from h.ge)))
    exact .trans _ _ _ (.rel _ _ (Or.inl link.symm)) (.trans _ _ _ (oldPair away z ne) ih)

/-- Matching edges at Check use the *new* matching; W arcs continue to use
only link edges and unchanged relay pairings. -/
theorem localExit (away : Away ids r pp qq) {u : G.V} (hp : IsPairing (qq u)) {W : Pairs (G.deg u)}
    (escape : Escapes (qq u) W)
    (arc : ∀ i j, (i,j) ∈ W → succPort ids r pp ⟨u,i⟩ = some ⟨u,j⟩)
    (count : ∀ i, i ∉ ends W → SuccCounting ids r pp ⟨u,i⟩)
    (i : Fin (G.deg u)) : Reaches ids r qq ⟨u,i⟩ := by
  have liftPath {p q} (c : Connected (qq u) W p q) : SameCircuit qq ⟨u,p⟩ ⟨u,q⟩ := by
    induction c with
    | refl => exact .refl _
    | matchEdge e =>
      have eq := lookup (hp.nodup_iff.mpr (List.nodup_finRange _)) e
      exact .rel _ _ (Or.inr (by simp [partner,eq]))
    | arc e => rcases e with h|h; exact trail away (arc _ _ h); exact .symm _ _ (trail away (arc _ _ h))
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ a b => exact .trans _ _ _ a b
  obtain ⟨j,path,free⟩ := escape i
  obtain ⟨z,hz,le⟩ := count j free
  exact ⟨z,.trans _ _ _ (liftPath path) (trail away hz),le⟩

/-- Old connectivity need not survive at Check. What survives is the
existence of a path to some Counting port. -/
theorem valid (hx : ValidConfig G ids r x) (hp : ∀ v, IsPairing (y v).2) (hn : ∀ v, (y v).1 = .none)
    (away : Away ids r (pairsOf G x) (pairsOf G y))
    (check : ∀ u, ids u + 1 = r → ∀ i, Reaches ids r (pairsOf G y) ⟨u,i⟩) :
    ValidConfig G ids (r+1) y := by
  let good := Reaches ids r (pairsOf G y)
  have old {p q} (h : SameCircuit (pairsOf G x) p q) : good p ↔ good q := by
    induction h with
    | refl => rfl
    | rel p q e =>
      rcases e with eq|eq
      · exact along (.rel _ _ (Or.inl eq))
      · subst q; by_cases hi : ids p.1 + 1 = r
        · have atNode : (partner (pairsOf G x) p).1 = p.1 := by unfold partner; split <;> rfl
          exact iff_of_true (check _ hi p.2) (check (partner (pairsOf G x) p).1 (by rw [atNode,hi]) (partner (pairsOf G x) p).2)
        · exact along (oldPair away p hi)
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  refine ⟨hp,?_,hn⟩
  intro p; obtain ⟨q,c,hq⟩ := hx.2.1 p
  have gq : good q := by
    by_cases eq : ids q.1 + 1 = r
    · exact check _ eq q.2
    · unfold NonRelay at hq; exact ⟨q,.refl _,by omega⟩
  obtain ⟨a,path,le⟩ := (old c).mpr gq
  exact ⟨a,path,Nat.succ_le_succ le⟩

end EulerianLE.GammaLift

namespace EulerianLE.CounterResponse
open ChunkParallel PairEvaluation
variable {d : ℕ} {x : ChunkIO d} {c z : LConfig (Prog x)}

private def OutputOK (x : ChunkIO d) (c : LConfig (Prog x)) : Prop :=
  match c.status with
  | .asleep => True
  | .running st => (st : RunState d (Store d)).ctx.store = Store.fresh x
  | .completed o => o = x

private theorem frame {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ok : OutputOK x c)
    (step : c.opStep = some z) : OutputOK x z := by
  let st : (Prog x).State := ⟨ctx,[.code .done],some bs⟩
  have instr : Dispatch ctx [.code .done] bs PairParallel.Out ((Prog x).step st) := dispatch ..
  change c.status = .running st at hs
  simp only [OutputOK,hs,st] at ok
  simp only [LConfig.opStep,hs] at step
  generalize hi : (Prog x).step st = ins at instr step
  cases instr with
  | join => cases Option.some.inj step; exact ok
  | halt j hp =>
    obtain ⟨i,_,hh⟩ := picked tr hp; cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
  | tau j c' s hp | send j _ c' s hp =>
    obtain ⟨i,_,hh⟩ := picked tr hp
    cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
    all_goals
      simp only [Option.some.injEq] at step; subst z; simp only [OutputOK]
      first | rw [← hh.2.1]; exact ok | rw [← hh.1]; exact ok
  | test gs sc _ success =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at step
    | some v =>
      obtain ⟨n,g,p⟩ := v; obtain ⟨_,j,f,hp,hsc⟩ := success _ _ _ _ hf
      obtain ⟨i,_,hh⟩ := picked tr hp
      have same : (f p).1.store = ctx.store := by
        cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
        all_goals obtain ⟨rfl,rfl⟩ := hh; rfl
      cases ht : g.take <;> simp [hf,ht] at step <;> subst z <;> simp only [OutputOK,hsc,same,ok]

private theorem keep (inv : Shape x c) (ok : OutputOK x c) (step : LStep _ c z) : OutputOK x z := by
  cases step with
  | wake => rfl
  | deliver => exact ok
  | op _ op =>
    cases inv with
    | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
    | par _ _ _ hs tr _ => exact frame hs tr ok op
    | start hs _ | reset _ hs _ | spawn _ hs _ | join _ hs _ | finish _ hs _ =>
      simp only [OutputOK,hs] at ok
      rw [LConfig.opStep,hs] at op; change some _ = some z at op; symm at op; cases Option.some.inj op
      first | rfl | exact ok | change (_,_) = x; simp [ok,Store.fresh]

private inductive Ended (x : ChunkIO d) (c : LConfig (Prog x)) : Prop where
  | joined (ctx) (hs : c.status = .running ⟨ctx,[.code .done],none⟩)
  | empty (ctx) (hs : c.status = .running ⟨ctx,[],none⟩)
  | done (o) (hs : c.status = .completed o)

private theorem endRun {f : Hist (Prog x)} (ex : Execution f) {t a}
    (last : Ended x (f t a)) (ok : OutputOK x (f t a)) : ∃ u b, (f u b).status = .completed x := by
  have finish (t a ctx) (hs : (f t a).status = .running ⟨ctx,[],none⟩) (same : ctx.store = Store.fresh x) :
      ∃ u b, (f u b).status = .completed x := by
    obtain ⟨b,step⟩ := ex.go t a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    refine ⟨t+1,b,?_⟩; rw [← Option.some.inj step]
    change Status.completed (ctx.store.result,ctx.store.pi) = _; rw [same]; rfl
  cases last with
  | joined ctx hs =>
    obtain ⟨b,step⟩ := ex.go t a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    exact finish (t+1) b ctx (by rw [← Option.some.inj step]) (by simpa only [OutputOK,hs] using ok)
  | empty ctx hs => exact finish t a ctx hs (by simpa only [OutputOK,hs] using ok)
  | done o hs => simp only [OutputOK,hs] at ok; exact ⟨t,a,by rw [hs,ok]⟩

private theorem disabledPar {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls)
    (off : c.enabled = false) :
    (∀ i, 0 < c.sent i) ∧ ¬ ∀ i, 2 ≤ c.queue i + c.consumed i := by
  simp only [LConfig.enabled,hs] at off
  cases ins : (Prog x).step ⟨ctx,[.code .done],some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step PairParallel.Out ⟨ctx,[.code .done],some bs⟩ = .test gs fl sc at ins
  constructor
  · intro i; rw [(ct i).1]; by_contra! h
    have zero : ls i = .send₀ := by cases l : ls i <;> simp_all [ns]
    have active : bstep ctx (stk i (ls i)) ≠ .finished := by simp [zero,stk,bstep,BStep.sendAt]
    obtain ⟨g,f,eq,_⟩ := testCovers ins (show Pick ctx bs i.val (bstep ctx (stk i (ls i))) from ⟨_,tr.pos i,rfl⟩) active
    simp [zero,stk,bstep,BStep.sendAt] at eq
  · intro full
    obtain ⟨g,mem,j,f,pick⟩ := BranchProgress.waiting _ _ _ _ ins
    obtain ⟨i,_,e⟩ := picked tr pick
    obtain ⟨ports,need,_,_,_,_,_,_⟩ := testLine _ _ _ e
    have less : c.consumed i < 2 := by
      rw [(ct i).2.1]; cases l : ls i <;> simp [l,stk,bstep,takeN,nc] at e ⊢
    have hit := readyGuard g mem c.queue i (by simp [ports]) (by rw [need]; have := full i; omega) 0
    cases he : fireFrom c.queue gs 0 with
    | none => contradiction
    | some _ => simp [he] at off

end EulerianLE.CounterResponse

namespace EulerianLE.CounterResponse
open PairEvaluation
variable {d : ℕ}

structure Extra (x : ChunkIO d) {P : NodeProg d (ChunkIO d)} (f : Hist P) : Prop where
  first : ∃ t, ∀ i, 0 < (f t 0).sent i
  returns : (∃ t, ∀ u, t ≤ u → ∀ i, 2 ≤ (f u 0).queue i + (f u 0).consumed i) →
    ∃ t a, (f t a).status = .completed x

theorem extra {x : ChunkIO d} {P : NodeProg d (ChunkIO d)} {f : Hist P}
    (ex : Execution f) (same : ∀ t a, (f t a).status = (f t 0).status) (kind : P = Prog x) : Extra x f := by
  subst P
  have reached (t) : ∃ a, Shape x (f t a) ∧ OutputOK x (f t a) := by
    induction t with
    | zero => refine ⟨fun _ => 0,?_⟩; rw [ex.init]; exact ⟨.asleep _ rfl (fun _ => ⟨rfl,rfl,rfl⟩),trivial⟩
    | succ t ih =>
      obtain ⟨a,h,ok⟩ := ih; obtain ⟨b,e|step⟩ := ex.next t a
      · exact ⟨b,by rw [e]; exact ⟨h,ok⟩⟩
      · exact ⟨b,stable h step,keep h ok step⟩
  have sound (t a) : OutputOK x (f t a) := by
    obtain ⟨b,_,ok⟩ := reached t
    unfold OutputOK at ok ⊢; rw [same t b] at ok; rw [same t a]; exact ok
  let good (t : ℕ) := (∀ i, 0 < (f t 0).sent i) ∧
    ((∀ i, 2 ≤ (f t 0).queue i + (f t 0).consumed i) → ∃ u b, (f u b).status = .completed x)
  have finished (t a) (ct : Counters (x := x) (f t a) (fun _ => .exit)) (last : Ended x (f t a)) : good t := by
    refine ⟨?_,fun _ => endRun ex last (sound t a)⟩
    intro i; rw [← (ex.vals t a).1,(ct i).1]; exact Nat.zero_lt_succ _
  have loop (m : ℕ) (t a ctx bs ls) (eq : remaining ls = m)
      (hs : (f t a).status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters (x := x) (f t a) ls) :
      ∃ u, t ≤ u ∧ good u := by
    induction m using Nat.strong_induction_on generalizing t a ctx bs ls with
    | h m ih =>
      cases en : (f t a).enabled with
      | false =>
        refine ⟨t,le_rfl,?_⟩; obtain ⟨s,r,q⟩ := ex.vals t a
        obtain ⟨pos,missing⟩ := disabledPar hs tr ct en
        rw [s] at pos; rw [r,q] at missing
        exact ⟨pos,fun h => (missing h).elim⟩
      | true =>
        obtain ⟨b,step⟩ := ex.go t a en
        cases parStep hs tr ct step with
        | joined ctx' hs' ct' => exact ⟨t+1,by omega,finished _ _ ct' (.joined ctx' hs')⟩
        | parallel ctx' bs' ls' hs' tr' lt ct' =>
          obtain ⟨u,le,h⟩ := ih (remaining ls') (by omega) (t+1) b ctx' bs' ls' rfl hs' tr' ct'
          exact ⟨u,by omega,h⟩
  have spawned (v a ctx) (hs : (f v a).status = .running ⟨ctx,[.code (fork d)],none⟩)
      (ct : Counters (x := x) (f v a) (fun _ => .send₀)) : ∃ u, v ≤ u ∧ good u := by
    obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    have eq := Option.some.inj step
    obtain ⟨u,vu,ok⟩ := loop _ (v+1) b ctx _ _ rfl (by rw [← eq]) initialTracks (by rw [← eq]; exact ct)
    exact ⟨u,by omega,ok⟩
  have reset (v a ctx) (hs : (f v a).status = .running ⟨ctx,[.code (.resetCounters (fork d))],none⟩)
      (ct : Counters (x := x) (f v a) (fun _ => .send₀)) : ∃ u, v ≤ u ∧ good u := by
    obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    have eq := Option.some.inj step
    have next : ∃ z, (f (v+1) b).status = .running ⟨z,[.code (fork d)],none⟩ := by rw [← eq]; exact ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := next
    obtain ⟨u,vu,ok⟩ := spawned (v+1) b z hz (by rw [← eq]; exact ct)
    exact ⟨u,by omega,ok⟩
  have eventually (t) : ∃ u, t ≤ u ∧ good u := by
    obtain ⟨w,awake⟩ := ex.awake
    suffices ∀ v a, t ≤ v → (f v a).status ≠ .asleep → Shape x (f v a) → ∃ u, t ≤ u ∧ good u by
      obtain ⟨a,h,_⟩ := reached (max t w); exact this _ _ (le_max_left _ _) (awake _ (le_max_right _ _) _) h
    intro v a le hw h
    cases h with
    | asleep hs _ => contradiction
    | join ctx hs ct => exact ⟨v,le,finished _ _ ct (.joined ctx hs)⟩
    | finish ctx hs ct => exact ⟨v,le,finished _ _ ct (.empty ctx hs)⟩
    | completed o hs ct => exact ⟨v,le,finished _ _ ct (.done o hs)⟩
    | par ctx bs ls hs tr ct =>
      obtain ⟨u,vu,ok⟩ := loop _ v a ctx bs ls rfl hs tr ct; exact ⟨u,le.trans vu,ok⟩
    | spawn ctx hs ct =>
      obtain ⟨u,vu,ok⟩ := spawned v a ctx hs ct; exact ⟨u,le.trans vu,ok⟩
    | reset ctx hs ct =>
      obtain ⟨u,vu,ok⟩ := reset v a ctx hs ct; exact ⟨u,le.trans vu,ok⟩
    | start hs ct =>
      obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
      rw [LConfig.opStep,hs] at step; change some _ = some _ at step
      have eq := Option.some.inj step
      have next : ∃ z, (f (v+1) b).status = .running ⟨z,[.code (.resetCounters (fork d))],none⟩ := by
        rw [← eq]; exact ⟨_,rfl⟩
      obtain ⟨z,hz⟩ := next
      obtain ⟨u,vu,ok⟩ := reset (v+1) b z hz (by rw [← eq]; exact ct)
      exact ⟨u,by omega,ok⟩
  constructor
  · obtain ⟨u,_,yes,_⟩ := eventually 0; exact ⟨u,yes⟩
  · rintro ⟨t,full⟩; obtain ⟨u,le,_,out⟩ := eventually t; exact out (full u le)

end EulerianLE.CounterResponse

namespace EulerianLE.ProbeClock
open PairFrame ProbeSignal
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {t : ℕ} {c : Env d} {m : Fin d → Fin d}

private def posts (ps : List (Fin d)) (k : Code d (Store d)) : Code d (Store d) :=
  ps.foldr (fun i k' => .get fun c => sendN i (2 - c.sig i) k') k
private def takes (ps : List (Fin d)) (k : Code d (Store d)) : Code d (Store d) :=
  ps.foldr (fun i k' => .get fun c => .recv i (2 - c.rho i) k') k
private def Binary (v : Fin d → ℕ) := ∀ i, v i = 0 ∨ v i = 2

theorem postAll (clk : Clock f) (ps : List (Fin d)) {k} (atC : At f t c [.code (posts ps k)]) (binary : Binary c.sig) :
    ∃ u w, At f u w [.code k] ∧ w.store = c.store ∧ w.rho = c.rho ∧ ∀ i, i ∈ ps ∨ c.sig i = 2 → w.sig i = 2 := by
  induction ps generalizing t c with
  | nil => exact ⟨_,_,atC,rfl,rfl,by simp⟩
  | cons p ps ih =>
    have a : At f (t+1) c [.code (sendN p (2-c.sig p) (posts ps k))] := tau clk atC rfl rfl rfl
    rcases binary p with zero|full
    · rw [zero] at a
      let z := sendCtx (sendCtx c p) p
      have b : At f (t+3) z [.code (posts ps k)] := send clk (send clk a)
      have eq : z.sig = Function.update c.sig p 2 := by simp [z,sendCtx,zero]
      have bin : Binary z.sig := by intro j; by_cases h : j = p; simp [eq,h]; simpa [eq,h] using binary j
      obtain ⟨u,w,done,st,r,used⟩ := ih b bin
      refine ⟨u,w,done,st,r,?_⟩; intro j h; apply used
      by_cases e : j = p
      · simp [eq,e]
      · simpa [eq,e] using h
    · rw [full] at a
      obtain ⟨u,w,done,st,r,used⟩ := ih (t := t+1) (c := c) a binary
      refine ⟨u,w,done,st,r,?_⟩; intro j h; apply used
      simp only [List.mem_cons] at h
      rcases h with (rfl|mem)|eq; exact Or.inr full; exact Or.inl mem; exact Or.inr eq

/-- A blocked residual receive would freeze *all* the Check send counts at
2. Under exactly that cap the reverse trail must supply the missing pair. -/
private theorem residual (clk : Clock f) (sig : Signals m f) (inv : Function.Involutive m)
    {p k} (atC : At f t c [.code (.recv p 2 k)]) (all : ∀ j, c.sig j = 2) (zero : c.rho p = 0) :
    ∃ u, At f u (takeCtx (takeCtx c p) p) [.code k] := by
  by_cases ready : ∃ u, At f u c [.code (.recv p 2 k)] ∧ 2 ≤ (f u 0).queue p
  · obtain ⟨u,h,q⟩ := ready; exact ⟨u+3,receive clk h q⟩
  have still (u) (le : t ≤ u) : At f u c [.code (.recv p 2 k)] := by
    induction u,le using Nat.le_induction with
    | base => exact atC
    | succ u _ ih =>
      let sc : ℕ → Fin d → RunState d (Store d) := fun _ _ => ⟨c,[.code (takeN p 2 k)],none⟩
      apply frozen clk (g := ⟨2,{p},false⟩) (sc := sc) ih rfl
      cases e : (Guard.mk 2 {p} false).select (f u 0).queue with
      | none => rfl
      | some j =>
        have h := List.find?_some e; simp at h
        exact (ready ⟨u,ih,h.1 ▸ h.2⟩).elim
  have bounded (u j) : (f u 0).sent j ≤ 2 := by
    rcases le_total t u with le|le
    · rw [(still u le).sent,all]
    · exact (sig.grows le j).trans (by rw [atC.sent,all])
  obtain ⟨u,le,h⟩ := sig.reply bounded t (m p) (by rw [atC.sent,all])
  rw [inv p,(still u le).used,zero,Nat.add_zero] at h
  exact (ready ⟨u,still u le,h⟩).elim

theorem takeAll (clk : Clock f) (sig : Signals m f) (inv : Function.Involutive m)
    (ps : List (Fin d)) {k} (atC : At f t c [.code (takes ps k)]) (all : ∀ j, c.sig j = 2) (bin : Binary c.rho) :
    ∃ u w, At f u w [.code k] ∧ w.store = c.store ∧ w.sig = c.sig ∧ ∀ i, i ∈ ps ∨ c.rho i = 2 → w.rho i = 2 := by
  induction ps generalizing t c with
  | nil => exact ⟨_,_,atC,rfl,rfl,by simp⟩
  | cons p ps ih =>
    have a : At f (t+1) c [.code (.recv p (2-c.rho p) (takes ps k))] := tau clk atC rfl rfl rfl
    rcases bin p with zero|full
    · rw [zero] at a
      let z := takeCtx (takeCtx c p) p
      obtain ⟨v,b⟩ := residual clk sig inv (p := p) (k := takes ps k) a all zero
      have eq : z.rho = Function.update c.rho p 2 := by simp [z,takeCtx,zero]
      have bin' : Binary z.rho := by intro j; by_cases h : j = p; simp [eq,h]; simpa [eq,h] using bin j
      obtain ⟨u,w,done,st,r,used⟩ := ih (c := z) b all bin'
      refine ⟨u,w,done,st,r,?_⟩; intro j h; apply used
      by_cases e : j = p
      · simp [eq,e]
      · simpa [eq,e] using h
    · rw [full] at a
      have b : At f (t+2) c [.code (takes ps k)] := tau clk a rfl rfl rfl
      obtain ⟨u,w,done,st,r,used⟩ := ih b all bin
      refine ⟨u,w,done,st,r,?_⟩; intro j h; apply used
      simp only [List.mem_cons] at h
      rcases h with (rfl|mem)|eq; exact Or.inr full; exact Or.inl mem; exact Or.inr eq

theorem balance (clk : Clock f) (sig : Signals m f) (inv : Function.Involutive m) {k}
    (a : At f t c [.code (rebalanceB k)]) (l : CheckProbe.Ledger c.store c.sig c.rho) :
    ∃ u w, At f u w [.code k] ∧ w.store = c.store ∧ ∀ i, w.sig i = 2 ∧ w.rho i = 2 := by
  have bs : Binary c.sig := by intro i; rw [l.sent]; split <;> simp
  have br : Binary c.rho := by intro i; rw [l.consumed]; split <;> simp
  obtain ⟨u,y,b,st,eq,ys⟩ := postAll clk (List.finRange d) (k := takes (List.finRange d) k) a bs
  have all (i) := ys i (Or.inl (List.mem_finRange i))
  obtain ⟨v,z,h,st',ez,zr⟩ := takeAll clk sig inv (List.finRange d) b all (by rwa [eq])
  exact ⟨v,z,h,st'.trans st,fun i => ⟨by rw [ez,all],zr i (Or.inl (List.mem_finRange _))⟩⟩

end EulerianLE.ProbeClock

namespace EulerianLE.ProbeClock
open PairFrame CheckProbe ProbeSignal ProbeMark
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {t : ℕ} {c : Env d} {m : Fin d → Fin d}

theorem retained {c : Env d} {t : ℕ} (clk : Clock f) (signals : Signals m f) (inv : Function.Involutive m)
    (ledger : Ledger c.store c.sig c.rho) (ok : Correct m c.store) {k : C d} (a : At f t c [.code (loop k)]) :
    ∃ u w, At f u w [.code k] ∧ w.store.probeDone = true ∧ Correct m w.store ∧
      Ledger w.store w.sig w.rho ∧ w.store.pi = c.store.pi ∧ w.store.result = c.store.result ∧ ∀ p, w.store.pcls p ≠ .unclassified := by
  cases pick : firstUnclassified c.store with
  | none =>
    have exit : At f (t+1) c [.code (.set tagDone k)] := tau clk a (by simp [RunState.step,bstep,loop,pick]) rfl rfl
    let w := {c with store := tagDone c.store}
    refine ⟨t+2,w,tau clk exit rfl rfl rfl,rfl,⟨ok.fresh,ok.known,ok.arcs⟩,
      ⟨ledger.balanced,ledger.disjoint,ledger.classified,ledger.sent,ledger.consumed⟩,rfl,rfl,?_⟩
    intro p; have no := List.find?_eq_none.mp pick p (List.mem_finRange p)
    simpa [w,tagDone] using no
  | some i =>
    have hi : c.store.pcls i = .unclassified := by simpa using List.find?_some pick
    obtain ⟨u,w,next,store,led⟩ := two clk signals inv ledger ok pick a
    have correct : Correct m w.store := store.symm ▸ ProbeMark.step inv ok i hi
    have less : (unclassifiedSet w.store).card < (unclassifiedSet c.store).card := by rw [store]; exact decreases _ _ _ hi
    obtain ⟨v,z,a',yes,ok',l,p,r,tot⟩ := retained clk signals inv led correct next
    refine ⟨v,z,a',yes,ok',l,?_,?_,tot⟩
    · rw [p,store]; unfold mark; split <;> rfl
    · rw [r,store]; unfold mark; split <;> rfl
termination_by (unclassifiedSet c.store).card

end EulerianLE.ProbeClock

namespace EulerianLE.ProbeClock
open PairFrame CheckProbe ProbeSignal ProbeMark GammaCut
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {t : ℕ} {c : Env d} {m : Fin d → Fin d}

private def testLocal (d : ℕ) : C d := .get fun c => if c.store.cll then
    cglB (.get fun c' => if c'.store.cgl then .set (fun s => {s with result := .leader}) .halt else .done)
  else .done
private def cllSet (d : ℕ) : C d := .set (fun s => {s with cll := !anyCounting s}) (testLocal d)
private def closePath (d : ℕ) : C d := .get fun c =>
  if anyCounting c.store then rebalanceB (.set finalSplice (cllSet d)) else cllSet d
private def mergeLoop (d : ℕ) : C d :=
  .loop (fun ctx => twoCycles ctx.store) (.set mergeStep .done) (closePath d)

private theorem mergeRun (clk : Clock f) {s z : Store d} {σ ρ} (path : CheckMerge.MergesTo s z)
    (a : At f t ⟨s,σ,ρ⟩ [.code (mergeLoop d)]) :
    ∃ u, At f u ⟨z,σ,ρ⟩ [.code (closePath d)] := by
  induction path generalizing t with
  | done no => exact ⟨t+1,tau clk a (by simp [RunState.step,bstep,mergeLoop,no]) rfl rfl⟩
  | @pass s z go _ ih =>
    have b : At f (t+1) ⟨s,σ,ρ⟩ [.code (.set mergeStep .done),.code (mergeLoop d)] :=
      tau clk a (by simp [RunState.step,bstep,mergeLoop,go]) rfl rfl
    have c : At f (t+2) ⟨mergeStep s,σ,ρ⟩ [.code .done,.code (mergeLoop d)] := tau clk b rfl rfl rfl
    exact ih (t := t+3) (tau clk c rfl rfl rfl)

private theorem returns (clk : Clock f) (a : At f t c [.code (cllSet d)]) (has : anyCounting c.store = true) :
    ∃ u, (f u 0).status = .completed (c.store.result,c.store.pi) ∧ (f u 0).sent = c.sig ∧ (f u 0).consumed = c.rho := by
  let w := {c with store := {c.store with cll := !anyCounting c.store}}
  have b : At f (t+1) w [.code (testLocal d)] := tau clk a rfl rfl rfl
  have no : w.store.cll = false := by simp [w,has]
  have z : At f (t+2) w [.code .done] := tau clk b (by simp [RunState.step,bstep,testLocal,no]) rfl rfl
  have e : At f (t+3) w [] := tau clk z rfl rfl rfl
  obtain ⟨r,h⟩ := clk.go (t+3) 0 (by rw [LConfig.enabled,e.run]; rfl)
  rw [LConfig.opStep,e.run] at h; change some _ = some _ at h
  have eq := Option.some.inj h; obtain ⟨hs,hr,_⟩ := clk.vals (t+3+1) r
  refine ⟨t+3+1,?_,?_,?_⟩
  · rw [←clk.status _ r,←eq]
  · rw [←hs,←eq]; exact e.sent
  · rw [←hr,←eq]; exact e.used

/-- The local certificate the graph argument needs after a negative Check. -/
structure Returns (m : Fin d → Fin d) (x y : ChunkIO d) : Prop where
  first : y.1 = x.1
  paired : IsPairing y.2
  paths : ∃ W, Escapes y.2 W ∧ (∀ i j, (i,j) ∈ W → m i = j ∧ i ≠ j) ∧ ∀ i, i ∉ ends W → m i = i

private theorem finishLocal (clk : Clock f) (sig : Signals m f) (inv : Function.Involutive m)
    (fixed : ∃ i, m i = i) (a : At f t c [.code (closePath d)]) (l : Ledger c.store c.sig c.rho)
    (ok : Correct m c.store) (tot : ∀ p, c.store.pcls p ≠ .unclassified) (stop : twoCycles c.store = false)
    (hp : IsPairing c.store.pi) (res : c.store.result = x.1) :
    ∃ u y, (f u 0).status = .completed y ∧ Returns m x y ∧ ∀ i, (f u 0).sent i = 2 ∧ (f u 0).consumed i = 2 := by
  obtain ⟨i,self⟩ := fixed
  have count := (ok.known _ (tot i)).1.mpr self
  have has : anyCounting c.store = true := List.any_eq_true.mpr ⟨i,List.mem_finRange i,decide_eq_true count⟩
  have free : i ∉ ends c.store.W := by rw [l.classified,count]; decide
  obtain ⟨pair,escape,fr⟩ := GammaCut.final c.store hp l.disjoint stop ⟨i,free⟩
  have b : At f (t+1) c [.code (rebalanceB (.set finalSplice (cllSet d)))] :=
    tau clk a (by simp [RunState.step,bstep,closePath,has]) rfl rfl
  obtain ⟨v,w,h,st,full⟩ := balance clk sig inv b l
  let z := {w with store := finalSplice w.store}
  have exit : At f (v+1) z [.code (cllSet d)] := tau clk h rfl rfl rfl
  have out : z.store = {c.store with pi := (finalSplice c.store).pi} := by change finalSplice w.store = _; rw [st]; exact fr
  have yes : anyCounting z.store = true := by rw [out]; exact has
  obtain ⟨u,done,hs,hr⟩ := returns clk exit yes
  rw [out] at done
  refine ⟨u,_,done,⟨res,pair,c.store.W,escape,?_,?_⟩,by rw [hs,hr]; exact full⟩
  · intro p q e; obtain ⟨eq,yes,no⟩ := (ok.arcs _ _).mp e
    exact ⟨eq,by rintro rfl; rw [yes] at no; contradiction⟩
  · intro p no; apply (ok.known p (tot p)).1.mp
    rw [l.classified] at no; have np := tot p
    cases e : c.store.pcls p with
    | counting => rfl
    | unclassified => exact (np e).elim
    | nonCounting => exact (no e).elim

theorem negative (clk : Clock f) (sig : Signals m f) (inv : Function.Involutive m)
    (fixed : ∃ i, m i = i) (hp : IsPairing x.2) :
    ∃ u y, (f u 0).status = .completed y ∧ Returns m x y ∧ ∀ i, (f u 0).sent i = 2 ∧ (f u 0).consumed i = 2 := by
  obtain ⟨t,init⟩ := wake clk
  let c : Env d := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
  let text := loop (afterText d)
  have a : At f (t+1) c [.code (.set (fun s => {s with W := []}) (.resetCounters text))] := tau clk init rfl rfl rfl
  have b : At f (t+2) c [.code (.resetCounters text)] := tau clk a rfl rfl rfl
  have ready : At f (t+3) c [.code (loop (afterText d))] := tau clk b rfl rfl rfl
  obtain ⟨u,w,h,_,ok,l,pi,res,tot⟩ := retained clk sig inv (CheckProbe.initial x) (ProbeMark.start m x) ready
  have step : At f (u+1) ⟨orientAll w.store,w.sig,w.rho⟩ [.code (mergeLoop d)] := tau clk h rfl rfl rfl
  have pair : IsPairing w.store.pi := by rw [pi]; exact hp
  obtain ⟨s,path,stop,ps,st⟩ := CheckMerge.exits (orientAll w.store) (CheckOrient.orientAllPairing _ pair l.disjoint) l.disjoint
  obtain ⟨v,exit⟩ := mergeRun clk path step
  have same : s = {w.store with pi := s.pi} := st
  refine finishLocal clk sig inv fixed exit ?_ ?_ ?_ stop ps ?_
  · change Ledger s w.sig w.rho; rw [same]; exact ⟨l.balanced,l.disjoint,l.classified,l.sent,l.consumed⟩
  · change Correct m s; rw [same]; exact ⟨ok.fresh,ok.known,ok.arcs⟩
  · change ∀ p, s.pcls p ≠ .unclassified; rw [same]; exact tot
  · change s.result = x.1; rw [same]; exact res

end EulerianLE.ProbeClock

namespace EulerianLE.PairParallel
open PairFrame PairFocus PairCell PairScript ChunkParallel BranchProgress
variable {d : ℕ} {x : ChunkIO d} {c z : LConfig (Prog x)}

private def Safe (x : ChunkIO d) (s : Store d) :=
  s.pi = x.2 ∧ s.result = x.1 ∧ s.term = false ∧ ∀ p, s.qout p = none ∨ s.qout p = some (.one false)

private theorem freshSafe (x : ChunkIO d) : Safe x (Store.fresh x) :=
  ⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩

private theorem safeStep {s w : Store d} (h : Safe x s) (fr : Preserves s w) : Safe x w := by
  refine ⟨fr.1.trans h.1,fr.2.1.trans h.2.1,fr.2.2.1.trans h.2.2.1,?_⟩
  intro p; rcases fr.2.2.2 p with eq|eq
  · rw [eq]; exact h.2.2.2 p
  · exact Or.inr eq

private theorem noSplice {s : Store d} (h : Safe x s) (ne : x.2 ≠ []) : afterRelay s = s := by
  have none : s.pi.find? (fun a => decide (s.qout a.1 = some (.one true))) = Option.none := by
    apply List.find?_eq_none.mpr; intro a _; rcases h.2.2.2 a.1 with e|e <;> simp [e]
  have all : allZero s = false := by
    apply Bool.eq_false_iff.mpr; intro yes
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (show s.pi ≠ [] by rwa [h.1])
    have bad := List.all_eq_true.mp yes a ha; rcases h.2.2.2 a.1 with e|e <;> simp [e] at bad
  simp only [afterRelay,none,all]; rw [← h.2.2.1]

private def CleanIO (v : Env d) : BStep d (Store d) → Prop
  | .send _ w _ => w.store = v.store
  | .block _ f => ∀ p, (f p).1.store = v.store
  | _ => True

private theorem cleanIO (v : Env d) (s : St d) : CleanIO v (bstep v s) := by
  cases s with
  | nil => trivial
  | cons a l =>
    cases a with
    | code c => cases c <;> simp only [bstep] <;>
        first | exact True.intro | exact Eq.refl _ | exact fun _ => rfl |
          (split <;> first | exact True.intro | exact fun _ => rfl)
    | orf st k => obtain ⟨i,j,line⟩ := st; cases line <;> simp [bstep,orStep,CleanIO,BStep.sendAt,BStep.takeAt]

private def Everyone {x : ChunkIO d} (c : LConfig (Prog x)) :=
  ∀ n i j, x.2[n]? = some (i,j) → ∃ N, Shape i j True n c N

private theorem trackAt {ctx} {bs : List (St d)} {u} {a : ℕ} (all : Everyone c) (len : bs.length = x.2.length)
    (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩) (sel : bs[a]? = some u) :
    ∃ i j, PairCell.Tracks i j True c.queue c.consumed c.sent u ∧ ctx.sig = c.sent := by
  have lt : a < x.2.length := by rw [←len]; exact List.getElem?_eq_some_iff.mp sel |>.choose
  obtain ⟨i,j,e⟩ : ∃ i j, x.2[a]? = some (i,j) := ⟨_,_,List.getElem?_eq_getElem lt⟩
  obtain ⟨N,shape⟩ := all _ _ _ e
  cases shape with
  | par w zs he watch _ =>
    rw [hs] at he; cases he
    obtain ⟨v,hv,_,tr⟩ := watch.2.here; rw [sel] at hv; cases hv; exact ⟨i,j,tr,watch.1⟩
  | asleep he _ | completed _ he _ => rw [hs] at he; contradiction
  | start he _ | reset he _ | get he _ | fork he _ | after _ _ he _ _ =>
    rw [hs] at he
    have impossible := congrArg (fun st : RunState d (Store d) => st.brs) (Status.running.inj he)
    contradiction

private theorem activePar {ctx bs} (all : Everyone c) (len : bs.length = x.2.length)
    (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩)
    (cap : ∀ p, c.consumed p ≤ 2) (full : ∀ p, c.sent p = 2) (off : c.enabled = false) : False := by
  simp only [LConfig.enabled,hs] at off
  cases ins : (Prog x).step ⟨ctx,[.code afterJoin],some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step Out ⟨ctx,[.code afterJoin],some bs⟩ = .test gs fl sc at ins
  obtain ⟨g,hg,n,f,u,sel,eq⟩ := BranchProgress.waiting _ _ _ _ ins
  obtain ⟨i,j,tr,sig⟩ := trackAt all len hs sel
  obtain ⟨_,m,_,rule,fit,_⟩ := unfoldStep tr sig (cap i) (cap j)
  rw [eq] at rule; obtain ⟨need,shape,_⟩ := rule
  rcases shape with ⟨_,_,small⟩ | ⟨p,rfl,ports,_⟩
  · rw [full,full] at small; omega
  have pos := (fit.2.2 p rfl).2
  have hit := readyGuard g hg c.queue p (by simp [ports]) (by rw [need]; omega) 0
  cases e : fireFrom c.queue gs 0 with
  | none => contradiction
  | some _ => simp [e] at off

end EulerianLE.PairParallel

namespace EulerianLE.PairParallel
open PairFrame PairFocus PairCell PairScript ChunkParallel BranchProgress PairEvaluation
variable {d : ℕ} {x : ChunkIO d} {c z : LConfig (Prog x)}

private def Valid (x : ChunkIO d) (c : LConfig (Prog x)) : Prop :=
  match c.status with
  | .asleep => True
  | .completed o => o = x
  | .running st =>
    let v := (st : RunState d (Store d))
    Safe x v.ctx.store ∧ (∀ bs, v.brs = some bs → bs.length = x.2.length) ∧
      v.main ≠ [.code (.set setResult .halt)] ∧ v.main ≠ [.code .halt]

private theorem healthy {ctx bs} (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩)
    (all : Everyone c) (ok : Valid x c) (cap : ∀ p, c.consumed p ≤ 2) (op : c.opStep = some z) : Valid x z := by
  have safe : Safe x ctx.store ∧ bs.length = x.2.length := by
    simp only [Valid,hs] at ok; exact ⟨ok.1,ok.2.1 bs rfl⟩
  let st : (Prog x).State := ⟨ctx,[.code afterJoin],some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx [Frame.code afterJoin] bs Out ((Prog x).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at op; generalize hi : (Prog x).step st = instr at ins op
  cases ins with
  | join => cases Option.some.inj op; exact ⟨safe.1,by simp,by simp [afterJoin,decideEnd],by simp [afterJoin,decideEnd]⟩
  | halt n pick =>
    obtain ⟨u,sel,eq⟩ := pick; obtain ⟨i,j,tr,sig⟩ := trackAt all safe.2 hs sel
    obtain ⟨_,_,_,rule,_⟩ := unfoldStep tr sig (cap i) (cap j); rw [eq] at rule; exact False.elim rule
  | tau n w t pick =>
    obtain ⟨u,sel,eq⟩ := pick; obtain ⟨i,j,tr,sig⟩ := trackAt all safe.2 hs sel
    obtain ⟨_,_,_,rule,_⟩ := unfoldStep tr sig (cap i) (cap j); rw [eq] at rule
    cases Option.some.inj op
    exact ⟨safeStep safe.1 rule.2.1,by simp [safe.2],by simp [afterJoin,decideEnd],by simp [afterJoin,decideEnd]⟩
  | send n p w t pick =>
    obtain ⟨u,_,eq⟩ := pick; have keep := cleanIO ctx u; rw [eq] at keep
    have same : w.store = ctx.store := keep
    cases Option.some.inj op
    exact ⟨same.symm ▸ safe.1,by simp [safe.2],by simp [afterJoin,decideEnd],by simp [afterJoin,decideEnd]⟩
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨u,g,p⟩ := triple; obtain ⟨_,n,f,⟨s,_,eq⟩,hsc⟩ := win _ _ _ _ hf
      have keep := cleanIO ctx s; rw [eq] at keep
      have same : (f p).1.store = ctx.store := keep p
      cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;>
        exact ⟨same.symm ▸ safe.1,by simp [safe.2],by simp [afterJoin,decideEnd],by simp [afterJoin,decideEnd]⟩

private theorem maintain {i j n N} (h : Shape i j True n c N) (ne : x.2 ≠ [])
    (all : Everyone c) (ok : Valid x c) (cap : ∀ p, c.consumed p ≤ 2) (step : LStep _ c z) : Valid x z := by
  cases step with
  | wake =>
    change Safe x (Store.fresh x) ∧ (∀ bs : List (St d), none = some bs → bs.length = x.2.length) ∧
      [Frame.code (chunkCode d .relay)] ≠ [.code (.set setResult .halt)] ∧ [Frame.code (chunkCode d .relay)] ≠ [.code .halt]
    exact ⟨freshSafe _,by simp,by simp [chunkCode,chunkB,relayChunkB,freshB,relayB],by simp [chunkCode,chunkB,relayChunkB,freshB]⟩
  | deliver => exact ok
  | op _ op =>
    cases h with
    | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
    | par ctx bs hs _ _ => exact healthy hs all ok cap op
    | start hs _ | reset hs _ | get hs _ | fork hs _ =>
      rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
      all_goals exact ⟨freshSafe _,by simp [Prog,chunkProg,Code.prog],by simp [makeBranches,afterJoin,decideEnd,relayB],by simp [makeBranches,afterJoin,relayB]⟩
    | after ctx stk hs code _ =>
      simp only [Valid,hs] at ok
      have safe : Safe x ctx.store := ok.1
      cases code with
      | set | halt => simp at ok
      | join =>
        rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
        exact ⟨by change Safe x (afterRelay ctx.store); rwa [noSplice safe ne],by simp,by simp [decideEnd],by simp [decideEnd]⟩
      | decide =>
        rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
        simp [Valid,safe.2.2.1,safe]
      | done =>
        rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
        exact ⟨safe,by simp,by simp,by simp⟩
      | empty =>
        rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
        change (ctx.store.result,ctx.store.pi) = x; rw [safe.1,safe.2.1]

private theorem separated {M : Pairs d} (h : (M.flatMap fun a => [a.1,a.2]).Nodup) {i j} (mem : (i,j) ∈ M) : i ≠ j := by
  induction M with
  | nil => contradiction
  | cons a M ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or] at h
    rcases List.mem_cons.mp mem with rfl|later
    · exact h.1.1
    · exact ih h.2.2 later

/-- All pairs are watched on the same local history. Once all sends have
stabilized, a residual blocked branch would have an enabled guard. -/
theorem relayReturn {P : NodeProg d (ChunkIO d)} {f : Hist P} (ex : Execution f) (kind : P = Prog x)
    (hp : IsPairing x.2) (ne : x.2 ≠ []) (cap : ∀ t p, (f t 0).consumed p ≤ 2)
    (full : ∃ t, ∀ u, t ≤ u → ∀ p, (f u 0).sent p = 2) : ∃ t a, (f t a).status = .completed x := by
  subst P
  have bound (t a p) : (f t a).consumed p ≤ 2 := by rw [(ex.vals t a).2.1]; exact cap t p
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne; obtain ⟨i,j⟩ := a
  obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
  have sel : x.2[n]? = some (i,j) := by simp [lt,eq]
  have nd := hp.nodup_iff.mpr (List.nodup_finRange _)
  have keep (t a u b) (all : Everyone (f t a)) (ok : Valid x (f t a)) (step : LStep _ (f t a) (f u b)) :
      Everyone (f u b) ∧ Valid x (f u b) := by
    obtain ⟨N,h⟩ := all n i j sel
    refine ⟨?_,maintain h ne all ok (bound _ _) step⟩
    intro k p q hk; obtain ⟨_,inv⟩ := all _ _ _ hk
    exact stable hp hk (separated nd (List.mem_of_getElem? hk)) inv step (fun _ _ _ => trivial)
  have reach (t) : ∃ a, Everyone (f t a) ∧ Valid x (f t a) := by
    induction t with
    | zero =>
      refine ⟨fun _ => 0,?_⟩; rw [ex.init]; exact ⟨fun _ _ _ _ => ⟨0,.asleep rfl (fun _ => ⟨rfl,rfl⟩)⟩,trivial⟩
    | succ t ih =>
      obtain ⟨a,all,ok⟩ := ih; obtain ⟨b,same|step⟩ := ex.next t a
      · exact ⟨b,by rw [same]; exact ⟨all,ok⟩⟩
      · exact ⟨b,keep _ _ _ _ all ok step⟩
  obtain ⟨w,awake⟩ := ex.awake; obtain ⟨v,done⟩ := full
  have settle (N t a) (hw : w ≤ t) (hv : v ≤ t) (all : Everyone (f t a)) (ok : Valid x (f t a))
      (h : Shape i j True n (f t a) N) : ∃ u b, (f u b).status = .completed x := by
    induction N using Nat.strong_induction_on generalizing t a with
    | h N ih =>
      cases en : (f t a).enabled with
      | true =>
        obtain ⟨b,step⟩ := ex.go t a en
        obtain ⟨M,less,next⟩ := op hp sel (separated nd ha) h step (fun _ _ _ => trivial)
        obtain ⟨all',ok'⟩ := keep t a (t+1) b all ok (.op _ _ step)
        exact ih M less _ _ (by omega) (by omega) all' ok' next
      | false =>
        cases h with
        | asleep hs _ => exact (awake t hw a hs).elim
        | completed o hs _ => simp only [Valid,hs] at ok; exact ⟨t,a,by rw [hs,ok]⟩
        | par ctx bs hs _ _ =>
          simp only [Valid,hs] at ok
          exact (activePar all (ok.2.1 bs rfl) hs (bound t a) (by rw [(ex.vals t a).1]; exact done t hv) en).elim
        | start hs _ | reset hs _ | get hs _ | fork hs _ => rw [LConfig.enabled,hs] at en; contradiction
        | after ctx stk hs code _ => cases code <;> rw [LConfig.enabled,hs] at en <;> contradiction
  obtain ⟨b,all,ok⟩ := reach (max w v); obtain ⟨N,h⟩ := all _ _ _ sel
  exact settle N _ _ (le_max_left _ _) (le_max_right _ _) all ok h

end EulerianLE.PairParallel

namespace EulerianLE.RelayCover
open TrailTransfer
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {pp : ∀ v, Pairs (G.deg v)}

def Inside (pp : ∀ v, Pairs (G.deg v)) (ys : List G.Port) (z : G.Port) :=
  ∃ y ∈ ys, z = y ∨ z = partner pp y

def Covered (ids : G.V → ℕ) (r : ℕ) (pp : ∀ v, Pairs (G.deg v)) (z : G.Port) :=
  NonRelay G ids r z.1 ∨ ∃ p : G.Port, NonRelay G ids r p.1 ∧ Inside pp (relayTrail ids r pp p).1 z

private theorem across {nr : G.V → Bool} {p q ys} (path : Route pp nr p q ys) :
    (G.link p = q ∨ Inside pp ys (G.link p)) ∧
    ∀ z, Inside pp ys z → G.link z = p ∨ G.link z = q ∨ Inside pp ys (G.link z) := by
  induction path with
  | edge p => exact ⟨Or.inl rfl,by simp [Inside]⟩
  | @relay p q y ys eq _ _ ih =>
    have lift {z} (h : Inside pp ys z) : Inside pp (y::ys) z := by
      obtain ⟨v,hv,e⟩ := h; exact ⟨v,List.mem_cons_of_mem _ hv,e⟩
    refine ⟨Or.inr ⟨y,List.mem_cons_self,Or.inl eq⟩,?_⟩
    rintro z ⟨v,hv,caseV⟩
    rcases List.mem_cons.mp hv with rfl|mem
    · rcases caseV with rfl|rfl
      · left; rw [←eq,G.link_involutive]
      · exact Or.inr (ih.1.imp_right lift)
    · rcases ih.2 z ⟨v,mem,caseV⟩ with first|last|inner
      · exact Or.inr (Or.inr ⟨y,List.mem_cons_self,Or.inr first⟩)
      · exact Or.inr (Or.inl last)
      · exact Or.inr (Or.inr (lift inner))

theorem cover {x : ∀ v, CIO G v} (hx : ValidConfig G ids r x) (z : G.Port) : Covered ids r (pairsOf G x) z := by
  let pp := pairsOf G x
  have hp : ∀ v, IsPairing (pp v) := hx.1
  let good := Covered ids r pp
  have pair (p) (h : good p) : good (partner pp p) := by
    rcases h with nr|⟨q,nr,y,hy,e⟩
    · left; unfold partner; split <;> exact nr
    · right; refine ⟨q,nr,y,hy,?_⟩
      rcases e with rfl|rfl; exact Or.inr rfl; exact Or.inl (TrailMate.mate hp _).2
  have cross (z) (h : good z) : good (G.link z) := by
    obtain ⟨p,nr,start⟩ : ∃ p : G.Port, NonRelay G ids r p.1 ∧ (z = p ∨ Inside pp (relayTrail ids r pp p).1 z) := by
      rcases h with nr|⟨p,nr,h⟩; exact ⟨z,nr,Or.inl rfl⟩; exact ⟨p,nr,Or.inr h⟩
    obtain ⟨q,hit,last,_⟩ := TrailMate.successor hp p nr
    have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
      route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
    have step : G.link z = p ∨ G.link z = q ∨ Inside pp (relayTrail ids r pp p).1 (G.link z) := by
      rcases start with rfl|inside; exact Or.inr (across path).1; exact (across path).2 z inside
    rcases step with e|e|inside
    · rw [e]; exact Or.inl nr
    · rw [e]; exact Or.inl last
    · exact Or.inr ⟨p,nr,inside⟩
  have shift {a b} (c : SameCircuit pp a b) : good a ↔ good b := by
    induction c with
    | refl => rfl
    | rel p q e =>
      rcases e with rfl|rfl
      · exact ⟨cross _,fun h => G.link_involutive p ▸ cross _ h⟩
      · exact ⟨pair _,fun h => (TrailMate.mate hp p).2 ▸ pair _ h⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  obtain ⟨q,conn,nr⟩ := hx.2.1 z
  exact (shift conn).mpr (Or.inl nr)

end EulerianLE.RelayCover

namespace EulerianLE.RoundEndpoints
open ProbeClock ProbeMap ProbeSignal PairEvaluation LocalHistory GammaLift
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _))

structure Hyp : Prop where
  graph : G.IsEulerian
  unique : Function.Injective ids
  pos : 1 ≤ r
  valid : ValidConfig G ids r x
  fair : IsFair ρ
  negative : ¬ ∃ u, IsLocalLeader ids r (pairsOf G x) u

private theorem checkAux {d : ℕ} {P : NodeProg d (ChunkIO d)} {input : ChunkIO d} {m : Fin d → Fin d}
    {f : Hist P} (kind : P = Prog input) (ex : Execution f)
    (same : ∀ t a, (f t a).status = (f t 0).status)
    (sig : Signals m f) (inv : Function.Involutive m) (fixed : ∃ i, m i = i) (hp : IsPairing input.2) :
    ∃ u y, (f u 0).status = .completed y ∧ Returns m input y ∧ ∀ i, (f u 0).sent i = 2 ∧ (f u 0).consumed i = 2 := by
  subst P; exact negative ⟨ex,same⟩ sig inv fixed hp

theorem check (h : Hyp ρ) (u : G.V) (hu : ids u + 1 = r) :
    ∃ m t y, Describes ids r (pairsOf G x) u m ∧ (ρ.cfg t).status u = .completed y ∧
      Returns m (x u) y ∧ ∀ i, (ρ.cfg t).sent ⟨u,i⟩ = 2 ∧ (ρ.cfg t).consumed ⟨u,i⟩ = 2 := by
  obtain ⟨m,desc⟩ := existsMap (pp := pairsOf G x) h.valid.1 h.unique hu
  have fixed : ∃ i, m i = i := by
    by_contra! ne; apply h.negative; refine ⟨u,hu,?_⟩
    intro i; exact ⟨⟨u,m i⟩,(desc.edge _ _).mpr ⟨rfl,Ne.symm (ne i)⟩,rfl⟩
  have kind : (roundAlg G ids r).progs x u = Prog (x u) := by
    change chunkProg _ (chunkKind r (ids u)) _ = chunkProg _ .check _
    have hr := h.pos; unfold chunkKind; split_ifs <;> first | rfl | omega
  obtain ⟨t,y,done,ok,counts⟩ := checkAux kind (execution ρ h.fair u) (fun _ _ => rfl)
    (signals ρ h.graph h.unique h.pos h.valid h.fair hu desc) desc.inv fixed (h.valid.1 u)
  exact ⟨m,t,y,desc,done,ok,counts⟩

private theorem counting (h : Hyp ρ) (u : G.V) (hu : r ≤ ids u) :
    CounterResponse.Profile (fun t a => view (ρ.cfg t) u a) ∧ CounterResponse.Extra (x u) (fun t a => view (ρ.cfg t) u a) := by
  have kind : (roundAlg G ids r).progs x u = chunkProg (G.deg u) .counting (x u) := by
    change chunkProg _ (chunkKind r (ids u)) _ = _
    simp [chunkKind,hu,show r ≠ 0 from Nat.ne_of_gt h.pos]
  exact ⟨CounterResponse.profile (x := x u) (execution ρ h.fair u) kind,
    CounterResponse.extra (execution ρ h.fair u) (fun _ _ => rfl) kind⟩

private theorem frozen (h : Hyp ρ) {t u} {v : G.V} {y} (done : (ρ.cfg t).status v = .completed y) (le : t ≤ u)
    (p : Fin (G.deg v)) : (ρ.cfg u).sent ⟨v,p⟩ = (ρ.cfg t).sent ⟨v,p⟩ := by
  suffices (ρ.cfg u).status v = .completed y ∧ (ρ.cfg u).sent ⟨v,p⟩ = (ρ.cfg t).sent ⟨v,p⟩ from this.2
  induction u,le using Nat.le_induction with
  | base => exact ⟨done,rfl⟩
  | succ u _ ih =>
    let f := fun t a => view (ρ.cfg t) v a
    have old : (f u 0).status = .completed y := ih.1
    obtain ⟨a,e⟩ := (execution ρ h.fair v).next u 0
    change (f (u+1) a).status = .completed y ∧ (f (u+1) a).sent p = (ρ.cfg t).sent ⟨v,p⟩
    rcases e with eq|step
    · change f (u+1) a = f u 0 at eq; rw [eq]; exact ih
    · change LStep _ (f u 0) (f (u+1) a) at step
      generalize f (u+1) a = z at step ⊢
      cases step with
      | wake hw => rw [old] at hw; contradiction
      | deliver => exact ih
      | op _ op => simp [LConfig.opStep,old] at op

theorem initial (h : Hyp ρ) (p : G.Port) (nr : NonRelay G ids r p.1) :
    (∀ t, (ρ.cfg t).sent p ≤ 2) ∧ (∃ t, 0 < (ρ.cfg t).sent p) := by
  obtain ⟨u,i⟩ := p; change r ≤ ids u + 1 at nr
  by_cases hu : r ≤ ids u
  · obtain ⟨a,b⟩ := counting ρ h u hu; obtain ⟨t,ht⟩ := b.first
    exact ⟨fun t => (a.bounded t i).1,t,ht i⟩
  obtain ⟨_,t,_,_,done,_,full⟩ := check ρ h u (by omega)
  refine ⟨?_,t,by rw [(full i).1]; decide⟩
  intro s; rcases le_total s t with le|le
  · exact (QuietExit.sentMono ρ le _).trans (full i).1.le
  · exact ((frozen ρ h done le i).trans (full i).1).le

theorem edge (h : Hyp ρ) {p q : G.Port} (np : NonRelay G ids r p.1) (nq : NonRelay G ids r q.1)
    (hit : succPort ids r (pairsOf G x) p = some q) : ActsAsEdge ρ (pairsOf G x) p q (relayTrail ids r (pairsOf G x) p).1 :=
  (PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q np hit).2.1 fun t =>
    ⟨(initial ρ h p np).1 t,(initial ρ h q nq).1 t⟩

theorem sent (h : Hyp ρ) (p : G.Port) (nr : NonRelay G ids r p.1) : ∃ t, ∀ u, t ≤ u → (ρ.cfg u).sent p = 2 := by
  suffices ∃ t, (ρ.cfg t).sent p = 2 by
    obtain ⟨t,e⟩ := this
    exact ⟨t,fun u le => le_antisymm ((initial ρ h p nr).1 u) (e.ge.trans (QuietExit.sentMono ρ le p))⟩
  obtain ⟨q,hit,nq,_⟩ := TrailMate.successor (pp := pairsOf G x) h.valid.1 p nr
  obtain ⟨t,pos⟩ := (initial ρ h q nq).2
  obtain ⟨u,hu⟩ := (edge ρ h nr nq hit).2.1 t
  have delivered := pos.trans_le hu
  obtain ⟨v,i⟩ := p; change r ≤ ids v + 1 at nr
  by_cases hv : r ≤ ids v
  · obtain ⟨s,le,answers⟩ := (counting ρ h v hv).1.answers u
    exact ⟨s,answers i (delivered.trans_le (TrailWire.mono ρ _ le))⟩
  obtain ⟨_,s,_,_,_,_,full⟩ := check ρ h v (by omega)
  exact ⟨s,(full i).1⟩

theorem common {α : Type} [Fintype α] (P : α → ℕ → Prop) (h : ∀ i, ∃ t, ∀ u, t ≤ u → P i u) :
    ∃ t, ∀ u, t ≤ u → ∀ i, P i u := by
  choose f hf using h
  exact ⟨Finset.univ.sup f,fun u le i => hf i u ((Finset.le_sup (f := f) (Finset.mem_univ i)).trans le)⟩

theorem countDone (h : Hyp ρ) (v : G.V) (hv : r ≤ ids v) : ρ.CompletesWith v (x v) := by
  have delivery (i : Fin (G.deg v)) : ∃ t, ∀ u, t ≤ u → 2 ≤ (ρ.cfg u).delivered ⟨v,i⟩ := by
    have nr : NonRelay G ids r v := hv.trans (Nat.le_succ _)
    obtain ⟨q,hit,nq,_⟩ := TrailMate.successor (pp := pairsOf G x) h.valid.1 ⟨v,i⟩ nr
    obtain ⟨t,full⟩ := sent ρ h q nq
    obtain ⟨w,hw⟩ := (edge ρ h nr nq hit).2.1 t
    exact ⟨w,fun u le => (full t le_rfl).ge.trans (hw.trans (TrailWire.mono ρ _ le))⟩
  obtain ⟨t,_,done⟩ := (counting ρ h v hv).2.returns (common (fun i u => 2 ≤ (ρ.cfg u).delivered ⟨v,i⟩) delivery)
  exact ⟨t,done⟩

end EulerianLE.RoundEndpoints

namespace EulerianLE.RoundEndpoints
open ProbeClock ProbeMap PairEvaluation LocalHistory GammaLift TrailTransfer RelayCover
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _))

private theorem internal (h : Hyp ρ) (z : G.Port) (relay : ¬ NonRelay G ids r z.1) :
    (∀ t, (ρ.cfg t).consumed z ≤ 2) ∧ ∃ t, ∀ u, t ≤ u → (ρ.cfg u).sent z = 2 := by
  let pp := pairsOf G x
  obtain ⟨p,np,y,hy,whereZ⟩ := (cover h.valid z).resolve_left relay
  obtain ⟨q,hit,nq,_⟩ := TrailMate.successor (pp := pp) h.valid.1 p np
  have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
    route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
  have caps (t) := And.intro ((initial ρ h p np).1 t) ((initial ρ h q nq).1 t)
  have law := PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q np hit
  obtain ⟨a,pa⟩ := sent ρ h p np; obtain ⟨b,qb⟩ := sent ρ h q nq
  obtain ⟨⟨t,stable⟩,_⟩ := law.2.2 caps ⟨max a b,pa _ (le_max_left _ _),qb _ (le_max_right _ _)⟩ y hy
  constructor
  · intro u
    have bounds := (cut ρ path u (law.1 u (caps u).1 (caps u).2).1).2.2 y hy
    have w := TrailWire.wire ρ z u
    have le : (ρ.cfg u).consumed z ≤ (ρ.cfg u).sent (G.link z) := by unfold Config.delivered at w; omega
    apply le.trans
    rcases whereZ with rfl|rfl
    · exact bounds.1.trans (caps u).1
    · exact bounds.2.trans (caps u).2
  · refine ⟨t,?_⟩; intro u le
    obtain ⟨_,a,_,b⟩ := stable u le
    rcases whereZ with rfl|rfl; exact b; exact a

private theorem hasPort (g : G.IsEulerian) (v : G.V) : Nonempty (Fin (G.deg v)) := by
  obtain ⟨⟨u,i⟩⟩ := g.2.1
  have path := g.2.2 u v
  cases path with
  | refl => exact ⟨i⟩
  | tail _ h => obtain ⟨p,_,rfl⟩ := h; exact ⟨(G.link p).2⟩

private theorem relayDone (h : Hyp ρ) (v : G.V) (hv : ¬ NonRelay G ids r v) : ρ.CompletesWith v (x v) := by
  have kind : (roundAlg G ids r).progs x v = chunkProg _ .relay (x v) := by
    change chunkProg _ (chunkKind r (ids v)) _ = _
    unfold NonRelay at hv; unfold chunkKind; split_ifs <;> first | rfl | omega
  have hp := h.valid.1 v
  have ne : (x v).2 ≠ [] := by
    intro eq; obtain ⟨i⟩ := hasPort h.graph v
    have mem := hp.mem_iff.mpr (List.mem_finRange i); simp [eq] at mem
  have ports (p) := internal ρ h ⟨v,p⟩ hv
  have full := common (fun i t => (ρ.cfg t).sent ⟨v,i⟩ = 2) (fun p => (ports p).2)
  obtain ⟨t,_,done⟩ := PairParallel.relayReturn (execution ρ h.fair v) kind hp ne (fun t p => (ports p).1 t) full
  exact ⟨t,done⟩

private def Good (v : G.V) (y : CIO G v) : Prop :=
  ρ.CompletesWith v y ∧ y.1 = .none ∧ IsPairing y.2 ∧ (ids v + 1 ≠ r → y = x v) ∧
  (ids v + 1 = r → ∃ m, Describes ids r (pairsOf G x) v m ∧ Returns m (x v) y)

private theorem result (h : Hyp ρ) (v : G.V) : ∃ y, Good ρ v y := by
  by_cases eq : ids v + 1 = r
  · obtain ⟨m,t,y,d,done,cert,_⟩ := check ρ h v eq
    exact ⟨y,⟨t,done⟩,cert.first.trans (h.valid.2.2 v),cert.paired,fun ne => (ne eq).elim,fun _ => ⟨m,d,cert⟩⟩
  refine ⟨x v,?_,h.valid.2.2 v,h.valid.1 v,fun _ => rfl,fun e => (eq e).elim⟩
  by_cases le : r ≤ ids v
  · exact countDone ρ h v le
  · exact relayDone ρ h v (by unfold NonRelay; omega)

theorem output (h : Hyp ρ) : ∃ y, ρ.Outputs y ∧ ValidConfig G ids (r+1) y := by
  choose y hy using result ρ h
  have away : Away ids r (pairsOf G x) (pairsOf G y) := by
    intro v ne; exact congrArg Prod.snd ((hy v).2.2.2.1 ne)
  refine ⟨y,fun v => (hy v).1,valid h.valid (fun v => (hy v).2.2.1) (fun v => (hy v).2.1) away ?_⟩
  intro u hu i
  obtain ⟨m,desc,cert⟩ := (hy u).2.2.2.2 hu
  obtain ⟨W,esc,arcs,free⟩ := cert.paths
  exact localExit away cert.paired esc (fun p q e => (desc.edge p q).mpr (arcs p q e))
    (fun p e => (desc.fixed p).mp (free p e)) i

end EulerianLE.RoundEndpoints

namespace EulerianLE.GammaRing
open CheckProbe CheckCycles CheckMerge GammaReport GammaCut
variable {d : ℕ} {M W : Pairs d}

/-- When every port has an arc, no component can escape the cycle list. -/
theorem reportedAt (hp : IsPairing M) (nw : (ends W).Nodup) (total : ∀ i, i ∈ ends W) (i : Fin d) :
    ∃ A ∈ gammaCycles M W, i ∈ A := by
  by_contra! no
  obtain ⟨q,_,free⟩ := escape hp nw i no
  exact free (total q)

def RightWay (W : Pairs d) (a : Fin d × Fin d) := a.1 ∈ W.map Prod.snd ∧ a.2 ∈ W.map Prod.fst

theorem orient (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) (total : ∀ i, i ∈ ends s.W) :
    ∀ a ∈ (orientAll s).pi, RightWay s.W a := by
  intro a ha; by_contra bad
  have previous (M : Pairs d) (vs : List (Fin d)) (h : a ∈ orientCycle M s.W vs) : a ∈ M ∧ a.1 ∉ vs := by
    let parts := s.W.filter fun p => decide (p.1 ∈ vs ∧ p.2 ∈ vs)
    let arcs := parts.mergeSort lexLe
    have orig {p} (mem : p ∈ arcs) : p ∈ s.W :=
      (List.mem_filter.mp ((List.mergeSort_perm parts lexLe).mem_iff.mp mem)).1
    rcases List.mem_append.mp h with left|right
    · obtain ⟨mem,ok⟩ := List.mem_filter.mp left
      exact ⟨mem,(of_decide_eq_true ok).1⟩
    · obtain ⟨⟨b,c⟩,mem,eq⟩ := List.mem_map.mp right
      have rot := CheckOrient.rotate arcs
      have lt := rot.length_eq
      have hb : b ∈ s.W := by
        apply orig; rw [← List.map_fst_zip (le_of_eq lt.symm)]
        exact List.mem_map.mpr ⟨(b,c),mem,rfl⟩
      have hc : c ∈ s.W := by
        apply orig; apply rot.mem_iff.mp; rw [← List.map_snd_zip (le_of_eq lt)]
        exact List.mem_map.mpr ⟨(b,c),mem,rfl⟩
      apply False.elim; apply bad; rw [←eq]
      exact ⟨List.mem_map.mpr ⟨b,hb,rfl⟩,List.mem_map.mpr ⟨c,hc,rfl⟩⟩
  have untouched (cycles : List (List (Fin d))) (M : Pairs d)
      (mem : a ∈ cycles.foldl (fun m v => orientCycle m s.W v) M) : a ∈ M ∧ ∀ A ∈ cycles, a.1 ∉ A := by
    induction cycles generalizing M with
    | nil => exact ⟨mem,by simp⟩
    | cons v rest ih =>
      obtain ⟨inNew,avoid⟩ := ih (orientCycle M s.W v) mem
      obtain ⟨inOld,away⟩ := previous _ _ inNew
      exact ⟨inOld,by simpa using And.intro away avoid⟩
  obtain ⟨A,hA,ma⟩ := reportedAt hp nw total a.1
  exact (untouched (gammaCycles s.pi s.W) s.pi ha).2 A hA ma

theorem maintain (s : Store d) (h : ∀ a ∈ s.pi, RightWay s.W a) (a) (ha : a ∈ (mergeStep s).pi) : RightWay s.W a := by
  unfold mergeStep at ha
  cases e : gammaCycles s.pi s.W with
  | nil => rw [e] at ha; exact h _ ha
  | cons A rest =>
    cases rest with
    | nil => rw [e] at ha; exact h _ ha
    | cons B rest =>
      have pick (P : Fin d → Bool) {b} (hit : firstPairWith s.pi P = some b) : b ∈ s.pi := by
        unfold firstPairWith at hit
        obtain ⟨i,_,eq⟩ := Option.bind_eq_some_iff.mp hit
        exact List.mem_of_find?_eq_some eq
      rw [e] at ha; dsimp only at ha
      cases l : firstPairWith s.pi (fun i => decide (i ∈ A)) with
      | none => rw [l] at ha; exact h _ ha
      | some b =>
        cases r : firstPairWith s.pi (fun i => decide (i ∈ B)) with
        | none => rw [l,r] at ha; exact h _ ha
        | some c =>
          rw [l,r] at ha
          have hb := h _ (pick _ l); have hc := h _ (pick _ r)
          rcases List.mem_append.mp ha with old|fresh
          · exact h _ (List.mem_of_mem_erase (List.mem_of_mem_erase old))
          · simp at fresh; rcases fresh with rfl|rfl
            · exact ⟨hb.1,hc.2⟩
            · exact ⟨hc.1,hb.2⟩

theorem connected (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) (total : ∀ i, i ∈ ends s.W)
    (stop : twoCycles s = false) (i j) : Connected s.pi s.W i j := by
  obtain ⟨A,hA,ma⟩ := reportedAt hp nw total i
  obtain ⟨B,hB,mb⟩ := reportedAt hp nw total j
  have eq : A = B := by
    cases e : gammaCycles s.pi s.W with
    | nil => simp [e] at hA
    | cons X rest =>
      cases rest with
      | nil => simp [e] at hA hB; exact hA.trans hB.symm
      | cons => simp [twoCycles,e] at stop
  subst B; exact (supportOfMem hA).1.inside _ ma _ mb

end EulerianLE.GammaRing

namespace EulerianLE.FullTrail
open TrailTransfer
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}
    (ρ : Run P tag) {p q : G.Port} {pp : ∀ v, Pairs (G.deg v)} {nr : G.V → Bool} {ys : List G.Port}

/-- Equality across both endpoint cuts forces equality at every intervening
cut. This uses only the instantaneous part of the trail law. -/
theorem tight (path : Route pp nr p q ys) (t : ℕ) (fwd : ForwardsAway ρ pp ys t)
    (there : C ρ q t = S ρ p t) (back : C ρ p t = S ρ q t) :
    S ρ (G.link p) t = C ρ p t ∧ S ρ (G.link q) t = C ρ q t ∧
    ∀ z ∈ ys, let w := partner pp z;
      C ρ z t = S ρ p t ∧ S ρ w t = S ρ p t ∧ C ρ w t = S ρ q t ∧ S ρ z t = S ρ q t ∧
      S ρ (G.link z) t = C ρ z t ∧ S ρ (G.link w) t = C ρ w t := by
  have wire (z : G.Port) : C ρ z t ≤ S ρ (G.link z) t := by
    have := PulseAccounting.ledger ρ t z; unfold C S; omega
  induction path with
  | edge p => exact ⟨back.symm,by rw [G.link_involutive,there],by simp⟩
  | @relay p q y ys link _ path ih =>
    have later : ForwardsAway ρ pp ys t := fun z hz => fwd z (List.mem_cons_of_mem _ hz)
    obtain ⟨left,right,_⟩ := cut ρ path t later
    obtain ⟨a,b⟩ := fwd y List.mem_cons_self
    have post := wire (partner pp y); have pre := wire y
    have rev : G.link y = p := by rw [←link,G.link_involutive]
    rw [rev] at pre
    have za := wire p; rw [link] at za
    have zb := wire q
    change S ρ (partner pp y) t ≤ C ρ y t at a
    change S ρ y t ≤ C ρ (partner pp y) t at b
    have fw : C ρ y t = S ρ p t := le_antisymm pre (there.ge.trans (zb.trans (left.trans a)))
    have sw := le_antisymm (a.trans pre) (there.ge.trans (zb.trans left))
    have bw : C ρ (partner pp y) t = S ρ q t := le_antisymm (post.trans right) (back.ge.trans (za.trans b))
    have sy := le_antisymm (b.trans (post.trans right)) (back.ge.trans za)
    obtain ⟨wireW,wireQ,inner⟩ := ih later (there.trans sw.symm) bw
    refine ⟨by rw [link,sy,back],wireQ,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact ⟨fw,sw,bw,sy,by rw [rev,fw],wireW⟩
    · specialize inner z mem; rwa [sw] at inner

end EulerianLE.FullTrail

namespace EulerianLE.ProbeClock
open CheckProbe CheckCycles ProbeSignal PairFrame ProbeMark GammaRing
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {m : Fin d → Fin d}

structure Circle (m : Fin d → Fin d) (c : Env d) : Prop where
  matching : IsPairing c.store.pi
  path : ∀ i j, Connected c.store.pi c.store.W i j
  pair : ∀ a ∈ c.store.pi, c.rho a.1 = 2 ∧ c.sig a.1 = 0 ∧ c.rho a.2 = 0 ∧ c.sig a.2 = 2
  arc : ∀ i j, (i,j) ∈ c.store.W → m i = j ∧ i ≠ j
  ends : ∀ i, c.sig (m i) = c.rho i ∧ c.rho (m i) = c.sig i ∧
    ((c.sig i = 2 ∧ c.rho i = 0) ∨ (c.sig i = 0 ∧ c.rho i = 2))

private theorem direction {s z : Store d} (path : CheckMerge.MergesTo s z)
    (ok : ∀ a ∈ s.pi, RightWay s.W a) : ∀ a ∈ z.pi, RightWay z.W a := by
  induction path with
  | done _ => exact ok
  | @pass s z _ _ ih =>
    apply ih; intro a ha
    have same : (mergeStep s).W = s.W := by
      unfold mergeStep; split <;> first | rfl | (split <;> rfl)
    rw [same]; exact maintain s ok a ha

private theorem ringAt {c : Env d} (inv : Function.Involutive m) (nofix : ∀ i, m i ≠ i)
    (l : Ledger c.store c.sig c.rho) (ok : Correct m c.store) (tot : ∀ p, c.store.pcls p ≠ .unclassified)
    (stop : twoCycles c.store = false) (hp : IsPairing c.store.pi) (oriented : ∀ a ∈ c.store.pi, RightWay c.store.W a) :
    Circle m c ∧ anyCounting c.store = false := by
  have nc (i) : c.store.pcls i ≠ .counting := mt (ok.known i (tot i)).1.mp (nofix i)
  have total (p) : p ∈ ends c.store.W := by
    rw [l.classified]; cases e : c.store.pcls p with
    | unclassified => exact (tot p e).elim
    | counting => exact (nc p e).elim
    | nonCounting => rfl
  have no : anyCounting c.store = false := by
    apply List.any_eq_false.mpr; intro i _; simp [nc i]
  have ready : firstUnclassified c.store = none := by
    apply List.find?_eq_none.mpr; intro i _; simp [tot i]
  have usage := twoUsed l ready no
  have left (p) (h : p ∈ c.store.W.map Prod.fst) : c.sig p = 2 ∧ c.rho p = 0 := by
    have eq : c.sig p = 2 := by simp [l.sent,h]
    exact ⟨eq,by have := usage p; omega⟩
  have right (p) (h : p ∈ c.store.W.map Prod.snd) : c.sig p = 0 ∧ c.rho p = 2 := by
    have eq : c.rho p = 2 := by simp [l.consumed,h]
    exact ⟨by have := usage p; omega,eq⟩
  refine ⟨⟨hp,connected _ hp l.disjoint total stop,?_,?_,?_⟩,no⟩
  · intro a ha; obtain ⟨j,i⟩ := oriented a ha
    exact ⟨(right _ j).2,(right _ j).1,(left _ i).2,(left _ i).1⟩
  · intro i j h; obtain ⟨e,a,b⟩ := (ok.arcs _ _).mp h; exact ⟨e,by rintro rfl; rw [a] at b; contradiction⟩
  · intro i
    obtain ⟨j,h|h⟩ := GammaCut.touches (total i)
    · have e := ((ok.arcs _ _).mp h).1
      obtain ⟨a,b⟩ := left i (List.mem_map.mpr ⟨_,h,rfl⟩)
      obtain ⟨g,k⟩ := right j (List.mem_map.mpr ⟨_,h,rfl⟩)
      rw [e]; exact ⟨g.trans b.symm,k.trans a.symm,Or.inl ⟨a,b⟩⟩
    · have e : m i = j := (congrArg m ((ok.arcs _ _).mp h).1.symm).trans (inv j)
      obtain ⟨a,b⟩ := right i (List.mem_map.mpr ⟨_,h,rfl⟩)
      obtain ⟨g,k⟩ := left j (List.mem_map.mpr ⟨_,h,rfl⟩)
      rw [e]; exact ⟨g.trans b.symm,k.trans a.symm,Or.inr ⟨a,b⟩⟩

abbrev globalCheck (d : ℕ) : Code d (Store d) := cglB (.get fun c =>
  if c.store.cgl then .set (fun s => {s with result := .leader}) .halt else .done)

theorem positive (clk : Clock f) (sig : Signals m f) (inv : Function.Involutive m)
    (nofix : ∀ i, m i ≠ i) (hp : IsPairing x.2) :
    ∃ u w, At f u w [.code (globalCheck d)] ∧ Circle m w ∧ w.store.result = x.1 := by
  obtain ⟨t,init⟩ := wake clk
  let c : Env d := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
  let text := loop (afterText d)
  have a : At f (t+1) c [.code (.set (fun s => {s with W := []}) (.resetCounters text))] := tau clk init rfl rfl rfl
  have b : At f (t+2) c [.code (.resetCounters text)] := tau clk a rfl rfl rfl
  have ready : At f (t+3) c [.code (loop (afterText d))] := tau clk b rfl rfl rfl
  obtain ⟨u,w,h,_,ok,l,pi,res,tot⟩ := retained clk sig inv (CheckProbe.initial x) (ProbeMark.start m x) ready
  have step : At f (u+1) ⟨orientAll w.store,w.sig,w.rho⟩ [.code (mergeLoop d)] := tau clk h rfl rfl rfl
  have pair : IsPairing w.store.pi := by rw [pi]; exact hp
  have full (i) : i ∈ ends w.store.W := by
    rw [l.classified]; cases e : w.store.pcls i with
    | unclassified => exact (tot i e).elim
    | counting => exact (nofix i ((ok.known i (tot i)).1.mp e)).elim
    | nonCounting => rfl
  obtain ⟨s,path,stop,ps,st⟩ := CheckMerge.exits (orientAll w.store) (CheckOrient.orientAllPairing _ pair l.disjoint) l.disjoint
  have dir := direction path (orient w.store pair l.disjoint full)
  obtain ⟨v,exit⟩ := mergeRun clk path step
  have same : s = {w.store with pi := s.pi} := st
  let z : Env d := ⟨s,w.sig,w.rho⟩
  have led : Ledger s w.sig w.rho := by rw [same]; exact ⟨l.balanced,l.disjoint,l.classified,l.sent,l.consumed⟩
  have correct : Correct m s := by rw [same]; exact ⟨ok.fresh,ok.known,ok.arcs⟩
  have total : ∀ p, s.pcls p ≠ .unclassified := by rw [same]; exact tot
  obtain ⟨ring,no⟩ := ringAt (c := z) inv nofix led correct total stop ps dir
  have cll : At f (v+1) z [.code (cllSet d)] := tau clk exit (by change anyCounting s = false at no; simp [RunState.step,bstep,closePath,no,z]) rfl rfl
  let q : Env d := {z with store := {z.store with cll := !anyCounting z.store}}
  have set : At f (v+2) q [.code (testLocal d)] := tau clk cll rfl rfl rfl
  have yes : q.store.cll = true := by simp [q,no]
  refine ⟨v+3,q,tau clk set ?_ rfl rfl,⟨ring.matching,ring.path,ring.pair,ring.arc,ring.ends⟩,?_⟩
  · simp [RunState.step,bstep,testLocal,yes,globalCheck]
  · change s.result = x.1; rw [same]; exact res

end EulerianLE.ProbeClock
namespace EulerianLE.CircleCut
open ProbeClock ProbeMap PairEvaluation ProbeSignal LocalHistory PairFrame TrailTransfer CheckCycles GammaLift
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ u, CIO G u}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}

structure AllRelay (ℓ : G.V) : Prop where
  graph : G.IsEulerian
  unique : Function.Injective ids
  pos : 1 ≤ r
  valid : ValidConfig G ids r x
  fair : IsFair ρ
  atRoot : ids ℓ + 1 = r
  below : ∀ u, ids u < r

theorem only (h : AllRelay ρ ℓ) {u} (nu : NonRelay G ids r u) : u = ℓ := by
  have eq := h.atRoot; have := h.below u; unfold NonRelay at nu; apply h.unique; omega

structure Ready (ℓ : G.V) (t : ℕ) (m : Fin (G.deg ℓ) → Fin (G.deg ℓ)) (c : Env (G.deg ℓ)) : Prop where
  desc : Describes ids r (pairsOf G x) ℓ m
  circle : Circle m c
  retained : c.store.result = (x ℓ).1
  status : (ρ.cfg t).status ℓ = .running ⟨c,[.code (globalCheck _)],none⟩
  sent : ∀ i, S ρ ⟨ℓ,i⟩ t = c.sig i
  used : ∀ i, C ρ ⟨ℓ,i⟩ t = c.rho i

private theorem cutAux {d : ℕ} {P : NodeProg d (ChunkIO d)} {input : ChunkIO d} {m : Fin d → Fin d}
    {f : Hist P} (kind : P = Prog input) (ex : Execution f) (same : ∀ t a, (f t a).status = (f t 0).status)
    (sig : Signals m f) (inv : Function.Involutive m) (nf : ∀ i, m i ≠ i) (hp : IsPairing input.2) :
    ∃ t, ∃ c : Env d, ∃ st, (f t 0).status = .running st ∧ HEq st (RunState.mk c [.code (globalCheck d)] none) ∧
      Circle m c ∧ c.store.result = input.1 ∧ (f t 0).sent = c.sig ∧ (f t 0).consumed = c.rho := by
  subst P; obtain ⟨t,c,a,ok,res⟩ := positive ⟨ex,same⟩ sig inv nf hp
  exact ⟨t,c,_,a.run,HEq.rfl,ok,res,a.sent,a.used⟩

theorem boundary (h : AllRelay ρ ℓ) : ∃ t m c, Ready ρ ℓ t m c := by
  obtain ⟨m,desc⟩ := existsMap (pp := pairsOf G x) h.valid.1 h.unique h.atRoot
  have nf (i) : m i ≠ i := by
    intro eq; obtain ⟨q,_,le⟩ := (desc.fixed i).mp eq
    exact (not_le.mpr (h.below q.1)) le
  have kind : (roundAlg G ids r).progs x ℓ = Prog (x ℓ) := by
    change chunkProg _ (chunkKind r (ids ℓ)) _ = chunkProg _ .check _
    have hr := h.pos; have eq := h.atRoot; unfold chunkKind; split_ifs <;> first | rfl | omega
  obtain ⟨t,c,st,hs,eq,ok,res,s,u⟩ := cutAux kind (execution ρ h.fair ℓ) (fun _ _ => rfl)
    (signals ρ h.graph h.unique h.pos h.valid h.fair h.atRoot desc) desc.inv nf (h.valid.1 ℓ)
  have e : (st : RunState (G.deg ℓ) (Store (G.deg ℓ))) = ⟨c,[.code (globalCheck _)],none⟩ := eq_of_heq eq
  subst st; exact ⟨t,m,c,desc,ok,res,hs,congrFun s,congrFun u⟩

variable {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}

def rep (x : ∀ u, CIO G u) (ℓ : G.V) (c : Env (G.deg ℓ)) := Function.update (pairsOf G x) ℓ c.store.pi

theorem away (h : AllRelay ρ ℓ) (c : Env (G.deg ℓ)) : Away ids r (pairsOf G x) (rep x ℓ c) := by
  intro v ne; exact Function.update_of_ne (show v ≠ ℓ by rintro rfl; exact ne h.atRoot) _ _

theorem pairing (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (v) : IsPairing (rep x ℓ c v) := by
  by_cases e : v = ℓ
  · subst v; simpa [rep] using a.circle.matching
  · simpa [rep,e,pairsOf] using h.valid.1 v

private theorem rootConnected (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (i j : Fin (G.deg ℓ)) :
    SameCircuit (rep x ℓ c) ⟨ℓ,i⟩ ⟨ℓ,j⟩ := by
  have arc (i j : Fin (G.deg ℓ)) (mem : (i,j) ∈ c.store.W) := trail (away ρ h c) ((a.desc.edge i j).mpr (a.circle.arc i j mem))
  have conn := a.circle.path i j
  induction conn with
  | refl => exact .refl _
  | matchEdge e =>
    have eq := lookup (a.circle.matching.nodup_iff.mpr (List.nodup_finRange _)) e
    exact .rel _ _ (Or.inr (by simp [partner,rep,eq]))
  | arc e => rcases e with l|l; exact arc _ _ l; exact .symm _ _ (arc _ _ l)
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ l r => exact .trans _ _ _ l r

theorem connected (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (p q : G.Port) : SameCircuit (rep x ℓ c) p q := by
  have liftOld {u v} (step : SameCircuit (pairsOf G x) u v) : SameCircuit (rep x ℓ c) u v := by
    induction step with
    | refl => exact .refl _
    | rel z w hzw =>
      rcases hzw with e|e
      · exact .rel _ _ (Or.inl e)
      · subst w; obtain ⟨v,i⟩ := z; by_cases hv : v = ℓ
        · subst v; unfold partner; split <;> exact rootConnected ρ h a _ _
        · exact .rel _ _ (Or.inr (by simp [partner,rep,hv]))
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
  obtain ⟨⟨v,i⟩,left,hv⟩ := h.valid.2.1 p; obtain ⟨⟨w,j⟩,right,hw⟩ := h.valid.2.1 q
  have ev : v = ℓ := only ρ h hv; have ew : w = ℓ := only ρ h hw
  subst v; subst w
  exact .trans _ _ _ (liftOld left) (.trans _ _ _ (rootConnected ρ h a i j) (.symm _ _ (liftOld right)))

end EulerianLE.CircleCut
namespace EulerianLE.CircleCut
open PairFrame TrailTransfer RelayCover CheckCycles
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ u, CIO G u}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}

def Split (t : ℕ) (p : G.Port) :=
  (S ρ p t = 2 ∧ C ρ p t = 0) ∨ (S ρ p t = 0 ∧ C ρ p t = 2)

def Painted (pp : ∀ v, Pairs (G.deg v)) (t : ℕ) (p : G.Port) := Split ρ t p ∧
  S ρ (G.link p) t = C ρ p t ∧ S ρ (partner pp p) t = C ρ p t

private theorem paintTrail (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (i : Fin (G.deg ℓ)) :
    let p : G.Port := ⟨ℓ,i⟩
    let pp := pairsOf G x
    S ρ (G.link p) t = C ρ p t ∧ ∀ y ∈ (relayTrail ids r pp p).1,
      C ρ y t = S ρ p t ∧ S ρ (partner pp y) t = S ρ p t ∧ C ρ (partner pp y) t = C ρ p t ∧
      S ρ y t = C ρ p t ∧ S ρ (G.link y) t = C ρ y t ∧ S ρ (G.link (partner pp y)) t = C ρ (partner pp y) t := by
  let p : G.Port := ⟨ℓ,i⟩; let q : G.Port := ⟨ℓ,m i⟩; let pp := pairsOf G x
  have diff : i ≠ m i := by
    intro eq; obtain ⟨v,_,le⟩ := (a.desc.fixed i).mp eq.symm; exact (not_le.mpr (h.below v.1)) le
  have hit : succPort ids r pp p = some q := (a.desc.edge _ _).mpr ⟨rfl,diff⟩
  have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
    route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
  have lim (i) : S ρ ⟨ℓ,i⟩ t ≤ 2 := by rw [a.sent]; rcases (a.circle.ends i).2.2 with v|v <;> omega
  have fwd := ((PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q h.atRoot.ge hit).1 t (lim i) (lim (m i))).1
  obtain ⟨s,r',_⟩ := a.circle.ends i
  have there : C ρ q t = S ρ p t := (a.used _).trans (r'.trans (a.sent _).symm)
  have back : C ρ p t = S ρ q t := (a.used _).trans (s.symm.trans (a.sent _).symm)
  obtain ⟨front,_,interior⟩ := FullTrail.tight ρ path t fwd there back
  exact ⟨front,by rw [← back] at interior; exact interior⟩

theorem painted (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (z : G.Port) : Painted ρ (rep x ℓ c) t z := by
  let pp := pairsOf G x
  have src (i) : Split ρ t ⟨ℓ,i⟩ := by unfold Split; rw [a.sent,a.used]; exact (a.circle.ends i).2.2
  have changePair (v : G.Port) (ne : v.1 ≠ ℓ) : partner (rep x ℓ c) v = partner pp v := by
    unfold partner rep; rw [Function.update_of_ne ne]
  by_cases root : z.1 = ℓ
  · obtain ⟨v,i⟩ := z; change v = ℓ at root; subst v
    refine ⟨src i,(paintTrail ρ h a i).1,?_⟩
    obtain ⟨j,e⟩ := GammaCut.touches (M := c.store.pi) (a.circle.matching.mem_iff.mpr (List.mem_finRange i))
    have hit := lookup (a.circle.matching.nodup_iff.mpr (List.nodup_finRange _)) e
    have eq : partner (rep x ℓ c) ⟨ℓ,i⟩ = ⟨ℓ,j⟩ := by simp [partner,rep,hit]
    rw [eq,a.sent,a.used]
    rcases e with fj|bj
    · obtain ⟨l,_,_,s⟩ := a.circle.pair _ fj; exact s.trans l.symm
    · obtain ⟨_,s,r',_⟩ := a.circle.pair _ bj; exact s.trans r'.symm
  obtain ⟨⟨v,i⟩,nr,y,hy,e⟩ := (cover h.valid z).resolve_left (fun hz => root (only ρ h hz))
  have eq : v = ℓ := only ρ h nr; subst v
  have color := src i
  obtain ⟨cy,sw,cw,sy,wy,ww⟩ := (paintTrail ρ h a i).2 y hy
  unfold Painted; rw [changePair z root]
  rcases e with rfl|rfl
  · refine ⟨?_,wy,sw.trans cy.symm⟩; unfold Split at color ⊢; rw [sy,cy]; exact color.symm.imp And.symm And.symm
  · refine ⟨?_,ww,?_⟩
    · unfold Split at color ⊢; rw [sw,cw]; exact color
    · rw [(TrailMate.mate (pp := pp) h.valid.1 y).2]; exact sy.trans cw.symm

theorem empty (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (z : G.Port) :
    (ρ.cfg t).queue z = [] ∧ (ρ.cfg t).transit z = [] := by
  have eq := (painted ρ h a z).2.1
  have wire := TrailWire.wire ρ z t
  unfold S C at eq; unfold Config.delivered at wire
  have zero : ((ρ.cfg t).queue z).length = 0 := by omega
  have zero' : ((ρ.cfg t).transit z).length = 0 := by omega
  exact ⟨List.length_eq_zero_iff.mp zero,List.length_eq_zero_iff.mp zero'⟩

end EulerianLE.CircleCut

namespace EulerianLE.PortOrbit
open Function
variable {G : Network} {pp : ∀ v, Pairs (G.deg v)} {cw : G.Port → Prop}

structure Ring (pp : ∀ v, Pairs (G.deg v)) (cw : G.Port → Prop) : Prop where
  pairing : ∀ v, IsPairing (pp v)
  connected : ∀ p q, SameCircuit pp p q
  flip : ∀ p, cw (G.link p) ↔ ¬ cw p
  swap : ∀ p, cw (partner pp p) ↔ ¬ cw p

variable (h : Ring pp cw)
include h

theorem direction (p) : cw (nextOut pp p) ↔ cw p := by
  rw [nextOut,h.swap,h.flip,not_not]

theorem identified {P : G.Port → Prop} (along : ∀ p, cw p → (P p ↔ P (nextOut pp p)))
    {p q} (start : cw p) (stop : cw q) : P p ↔ P q := by
  classical
  let chosen (p : G.Port) := if cw p then p else partner pp p
  have paired (p) : chosen (partner pp p) = chosen p := by
    by_cases e : cw p <;> simp [chosen,h.swap,e,(TrailMate.mate h.pairing p).2]
  have cross (p) (e : cw p) : P (chosen p) ↔ P (chosen (G.link p)) := by
    simpa [chosen,e,h.flip,nextOut] using along p e
  have same {p q} (path : SameCircuit pp p q) : P (chosen p) ↔ P (chosen q) := by
    induction path with
    | refl => rfl
    | rel p q step =>
      rcases step with rfl|rfl
      · by_cases e : cw p
        · exact cross p e
        · simpa only [G.link_involutive p] using (cross (G.link p) ((h.flip p).mpr e)).symm
      · rw [paired]
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r
  simpa only [chosen,start,stop,if_true] using same (h.connected p q)

/-- A one-way closed set on a finite directed cycle is also closed in the
other direction. Only outgoing ports participate in the recurrence. -/
theorem forward {P : G.Port → Prop} (step : ∀ p, cw p → P p → P (nextOut pp p))
    {p q} (start : cw p) (stop : cw q) (hp : P p) : P q := by
  apply (identified h (P := P) _ start stop).mp hp
  intro a ca; refine ⟨step a ca,?_⟩; intro next
  let f := nextOut pp
  have inj : Injective f := (show Involutive (partner pp) from fun i => (TrailMate.mate h.pairing i).2).injective.comp G.link_involutive.injective
  have reaches (n : ℕ) : cw (f^[n+1] a) ∧ P (f^[n+1] a) := by
    induction n with
    | zero => exact ⟨(direction h a).mpr ca,next⟩
    | succ n ih => rw [iterate_succ_apply']; exact ⟨(direction h _).mpr ih.1,step _ ih.1 ih.2⟩
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts a)).ne'
  have ret : f^[minimalPeriod f a] a = a := isPeriodicPt_minimalPeriod f a
  rw [e] at ret; exact ret ▸ (reaches n).2

theorem backward {P : G.Port → Prop} (step : ∀ p, cw p → P (nextOut pp p) → P p)
    {p q} (start : cw p) (stop : cw q) (hp : P p) : P q := by
  by_contra no
  exact forward h (P := fun z => ¬ P z) (fun z hz => mt (step z hz)) stop start no hp

end EulerianLE.PortOrbit

namespace EulerianLE.DoubleLap
open TrailTransfer PortOrbit
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}
    (ρ : Run P tag) {pp : ∀ v, Pairs (G.deg v)} {cw : G.Port → Prop} {root : G.Port} {T : ℕ}

/-- The local conditions refer to physical node executions. A single node
can host both the initiator and any number of participant branches. -/
structure Engine (T : ℕ) (pp : ∀ v, Pairs (G.deg v)) (cw : G.Port → Prop) (root : G.Port) : Prop where
  ring : Ring pp cw
  init : cw root
  start : 2 ≤ S ρ root T
  drain : ∀ t, T ≤ t → ∀ v, ∃ u, t ≤ u ∧ (ρ.cfg u).enabled v = false
  follow : ∀ p, cw p → ∀ u, T ≤ u → (ρ.cfg u).enabled p.1 = false →
    ∀ k ≤ 4, k ≤ D ρ (partner pp p) u → k ≤ S ρ p u
  advance : ∀ u, T ≤ u → (ρ.cfg u).enabled root.1 = false →
    ∀ k < 4, k ≤ D ρ (partner pp root) u → k+1 ≤ S ρ root u
  paid : ∀ p, cw p → p ≠ root → ∀ u, T ≤ u → S ρ p u ≤ C ρ (partner pp p) u
  joined : ∀ v u, T ≤ u → (ρ.cfg u).enabled v = false →
    (∀ i, cw ⟨v,i⟩ → 4 ≤ C ρ (partner pp ⟨v,i⟩) u) → ((ρ.cfg u).status v).isDone = true
  consumed : ∀ p, cw p → ∀ u, T ≤ u → (ρ.cfg u).enabled p.1 = false →
    4 ≤ D ρ (partner pp p) u → 4 ≤ C ρ (partner pp p) u
  last : ∀ u, ρ.CompletesAt root.1 u → T ≤ u ∧ (ρ.cfg u).enabled root.1 = true ∧ 4 ≤ C ρ (partner pp root) u

private theorem later (fair : IsFair ρ) (h : Engine ρ T pp cw root) (k : ℕ) (p) (hp : cw p)
    (sent : ∀ q, cw q → ∃ t, k ≤ S ρ q t) : ∃ t, T ≤ t ∧ k ≤ D ρ (partner pp p) t := by
  have pred : cw (G.link (partner pp p)) := (h.ring.flip _).mpr (by rw [h.ring.swap]; exact not_not.mpr hp)
  obtain ⟨t,st⟩ := sent _ pred
  obtain ⟨u,hu⟩ := TrailWire.arrive ρ fair (partner pp p) t
  exact ⟨max T u,le_max_left _ _,st.trans (hu.trans (TrailWire.mono ρ _ (le_max_right _ _)))⟩

private theorem lap (fair : IsFair ρ) (h : Engine ρ T pp cw root) {k : ℕ} (small : k ≤ 4)
    (base : ∃ t, k ≤ S ρ root t) : ∀ p, cw p → ∃ t, k ≤ S ρ p t := by
  intro p hp
  refine forward h.ring (P := fun z => ∃ t, k ≤ S ρ z t) ?_ h.init hp base
  rintro z hz ⟨t,st⟩
  obtain ⟨u,hu⟩ := TrailWire.arrive ρ fair (G.link z) t
  rw [G.link_involutive] at hu
  let next := nextOut pp z
  have eq : partner pp next = G.link z := (TrailMate.mate h.ring.pairing _).2
  obtain ⟨v,le,off⟩ := h.drain (max T u) (le_max_left _ _) next.1
  refine ⟨v,h.follow next ((direction h.ring z).mpr hz) v (le_trans (le_max_left _ _) le) off k small ?_⟩
  rw [eq]; exact st.trans (hu.trans (TrailWire.mono ρ _ (le_trans (le_max_right _ _) le)))

theorem four (fair : IsFair ρ) (h : Engine ρ T pp cw root) : ∀ p, cw p → ∃ t, 4 ≤ S ρ p t := by
  have next (k) (less : k < 4) (base : ∃ t, k ≤ S ρ root t) : ∃ t, k+1 ≤ S ρ root t := by
    obtain ⟨u,le,del⟩ := later ρ fair h k root h.init (lap ρ fair h less.le base)
    obtain ⟨v,uv,off⟩ := h.drain u le root.1
    exact ⟨v,h.advance v (le.trans uv) off k less (del.trans (TrailWire.mono ρ _ uv))⟩
  exact lap ρ fair h le_rfl (next 3 (by decide) (next 2 (by decide) ⟨T,h.start⟩))

theorem completes (fair : IsFair ρ) (h : Engine ρ T pp cw root) (v : G.V) :
    ∃ u, T ≤ u ∧ ((ρ.cfg u).status v).isDone = true := by
  classical
  have times (i : Fin (G.deg v)) : ∃ t, cw ⟨v,i⟩ → 4 ≤ D ρ (partner pp ⟨v,i⟩) t := by
    by_cases hi : cw ⟨v,i⟩
    · obtain ⟨t,_,del⟩ := later ρ fair h 4 _ hi (four ρ fair h); exact ⟨t,fun _ => del⟩
    · exact ⟨T,fun y => (hi y).elim⟩
  choose f hf using times
  obtain ⟨u,le,off⟩ := h.drain (max T (Finset.univ.sup f)) (le_max_left _ _) v
  have tu := le_trans (le_max_left _ _) le
  refine ⟨u,tu,h.joined v u tu off ?_⟩
  intro i hi; apply h.consumed ⟨v,i⟩ hi u tu off
  exact (hf i hi).trans (TrailWire.mono ρ _ ((Finset.le_sup (f := f) (Finset.mem_univ i)).trans (le_trans (le_max_right _ _) le)))

/-- At the very instant before completion, the fourth return already paid
for a complete traversal. All other physical nodes are disabled then. -/
theorem earlier (h : Engine ρ T pp cw root) (v : G.V) (ne : v ≠ root.1) (u : ℕ) (done : ρ.CompletesAt root.1 u) :
    ((ρ.cfg u).status v).isDone = true := by
  obtain ⟨le,on,full⟩ := h.last u done
  have off : (ρ.cfg u).enabled v = false := Bool.eq_false_iff.mpr fun e => ne (SchedulerGate.uniqueEnabled ρ u v _ e on)
  apply h.joined v u le off
  intro i hi
  refine backward h.ring (P := fun z => 4 ≤ C ρ (partner pp z) u) ?_ h.init hi full
  intro p hp next; by_cases eq : p = root
  · rwa [eq]
  change 4 ≤ C ρ (partner pp (partner pp (G.link p))) u at next
  rw [(TrailMate.mate h.ring.pairing _).2] at next
  have wire := TrailWire.wire ρ (G.link p) u; rw [G.link_involutive] at wire
  apply le_trans _ (h.paid p hp eq u le); unfold S; unfold C at next; unfold Config.delivered at wire; omega

end EulerianLE.DoubleLap

namespace EulerianLE.CircleCut
open PortOrbit TrailTransfer CheckCycles
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : PairFrame.Env (G.deg ℓ)}

def Clockwise (t : ℕ) (p : G.Port) := S ρ p t = 2

theorem ring (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) : Ring (rep x ℓ c) (Clockwise ρ t) := by
  refine ⟨pairing ρ h a,connected ρ h a,?_,?_⟩
  · intro p; obtain ⟨l,s,_⟩ := painted ρ h a p; unfold Clockwise; rw [s]; unfold Split at l; omega
  · intro p; obtain ⟨l,_,s⟩ := painted ρ h a p; unfold Clockwise; rw [s]; unfold Split at l; omega

private theorem lex {d : ℕ} {xs : Pairs d} (ne : xs ≠ []) : ∃ a ∈ xs, lexMin xs = some a := by
  let f := fun (m : Option (Fin d × Fin d)) (a : Fin d × Fin d) => match m with
    | none => some a
    | some b => if lexLe a b then some a else some b
  have go (ys : Pairs d) (b) : ∃ a, (a = b ∨ a ∈ ys) ∧ ys.foldl f (some b) = some a := by
    induction ys generalizing b with
    | nil => exact ⟨b,Or.inl rfl,rfl⟩
    | cons u us ih =>
      simp only [List.foldl_cons, f, List.mem_cons]
      by_cases e : lexLe u b = true
      · rw [if_pos e]; obtain ⟨a,r,s⟩ := ih u; exact ⟨a,Or.inr r,s⟩
      · rw [if_neg e]; obtain ⟨a,r,s⟩ := ih b; exact ⟨a,r.imp_right Or.inr,s⟩
  cases xs with
  | nil => contradiction
  | cons b ys => simp only [List.mem_cons]; exact go ys b

theorem port (h : AllRelay ρ ℓ) (v : G.V) : Nonempty (Fin (G.deg v)) := by
  obtain ⟨⟨u,i⟩⟩ := h.graph.2.1
  have path := h.graph.2.2 u v
  cases path with
  | refl => exact ⟨i⟩
  | tail _ e => obtain ⟨p,_,rfl⟩ := e; exact ⟨(G.link p).2⟩

theorem launch (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) :
    ∃ j : Fin (G.deg ℓ), Clockwise ρ t ⟨ℓ,j⟩ ∧ (lexMin c.store.pi).map Prod.snd = some j := by
  have ne : c.store.pi ≠ [] := by
    intro e; obtain ⟨i⟩ := port ρ h ℓ
    have mem := a.circle.matching.mem_iff.mpr (List.mem_finRange i); simp [e] at mem
  obtain ⟨b,hb,pick⟩ := lex ne
  refine ⟨b.2,(a.sent b.2).trans (a.circle.pair b hb).2.2.2,?_⟩
  rw [pick]; rfl

theorem before (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) {u : ℕ} (le : u ≤ t) (p : G.Port) :
    (Clockwise ρ t p → D ρ p u = 0) ∧ D ρ p u ≤ 2 := by
  have bound : D ρ p u ≤ C ρ p t := by
    apply (TrailWire.mono ρ p le).trans
    simp [Config.delivered,(empty ρ h a p).1,C]
  have shape := (painted ρ h a p).1; unfold Split at shape; unfold Clockwise; omega

end EulerianLE.CircleCut

namespace EulerianLE.LapScript
open PairFrame PairScript
variable {d : ℕ}

/-- The only changes permitted in a running group of branches. -/
structure Keeps (s z : Store d) : Prop where
  pi : z.pi = s.pi
  cls : ∀ p, s.qcls p = .nonCounting → z.qcls p = .nonCounting
  out : ∀ p, s.qout p = some .zero → z.qout p = some .zero

theorem Keeps.refl (s : Store d) : Keeps s s := ⟨rfl,fun _ => id,fun _ => id⟩

def Classified (i j : Fin d) (s : Store d) := s.qcls i = .nonCounting ∧ s.qcls j = .nonCounting
def Written (i j : Fin d) (s : Store d) := s.qout i = some .zero ∧ s.qout j = some .zero
def QuietBits (s : Store d) := (s.pi.any fun p => decide (s.qcls p.1 ≠ .nonCounting)) = false

/-- An assertion about the store at the current line. The peek flag
reserves a positive queue without consuming it. -/
structure Flags where
  cls : Bool := false
  written : Bool := false
  peek : Bool := false

def Flags.Holds (b : Flags) (i j : Fin d) (s : Store d) (q : ℕ) :=
  (b.cls = true → Classified i j s) ∧ (b.written = true → Written i j s) ∧ (b.peek = true → 0 < q)

abbrev Next (d : ℕ) := ℕ → ℕ → Flags → St d → Prop

def Rule (i j : Fin d) (init relay : Bool) (nxt : Next d) (k l : ℕ) (b : Flags) (z : Env d) : BStep d (Store d) → Prop
  | .finished => k = 4 ∧ l = 4 ∧ b.written = true ∧ (relay = true → b.cls = true)
  | .halt => False
  | .tau w s => w.sig = z.sig ∧ Keeps z.store w.store ∧ ∃ a : Flags,
      (a.cls = true → b.cls = true ∨ Classified i j w.store) ∧
      (a.written = true → b.written = true ∨ Written i j w.store) ∧
      (a.peek = true → b.peek = true) ∧ nxt k l a s
  | .send p w s => p = j ∧ w.store = z.store ∧ w.sig = Function.update z.sig j (z.sig j + 1) ∧
      (init = false → l+1 ≤ k) ∧ ∃ a : Flags, (a.cls = true → b.cls = true) ∧ a.written = false ∧
      a.peek = false ∧ nxt k (l+1) a s
  | .block g f => g.need = 1 ∧ i ∈ g.ports ∧ (∀ p ∈ g.ports, p = i ∨ p = j) ∧
      k < 4 ∧ l = (if init then k+1 else k) ∧ (relay = true → 2 ≤ k → b.cls = true) ∧
      (f i).1.store = z.store ∧ (f i).1.sig = z.sig ∧ ∃ a : Flags,
      (a.cls = true → b.cls = true) ∧ a.written = false ∧ (a.peek = true → g.take = false) ∧
      nxt (if g.take then k+1 else k) l a (f i).2

def Script (i j : Fin d) (init relay : Bool) : ℕ → Next d
  | 0 => fun k l b s => s = [] ∧ k = 4 ∧ l = 4 ∧ b.written = true ∧ (relay = true → b.cls = true)
  | n+1 => fun k l b s => ∀ z : Env d, z.sig i = 0 → z.sig j = l →
      (relay = true → b.peek = true → 2 ≤ k → QuietBits z.store) → Rule i j init relay (Script i j init relay n) k l b z (bstep z s)

variable {i j : Fin d} {a : Fin d × Fin d} {init relay : Bool} {n : ℕ}

def bare (relay : Bool) : Flags := {cls := relay}
def held (relay : Bool) : Flags := {cls := relay, peek := true}
def posted (relay : Bool) : Flags := {cls := relay, written := true}

private theorem endLine (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j init relay (n+3) 4 4 (bare relay) (AtOR a i j (.ret .zero)) := by
  intro z _ _ _; refine ⟨rfl,.refl _,bare relay,fun h => Or.inl h,by simp [bare],id,?_⟩
  intro c _ _ _
  have keep : Keeps c.store (setOut a .zero c.store) := by
    refine ⟨rfl,fun _ => id,?_⟩; intro p hp
    simp only [setOut,Function.update_apply]; split_ifs <;> first | rfl | exact hp
  refine ⟨rfl,keep,posted relay,fun h => Or.inl h,fun _ => Or.inr ?_,by simp [posted],?_⟩
  · change Written i j (setOut a .zero c.store)
    rcases ends with rfl|rfl <;> simp [Written,setOut,Function.update]
  · intro w _ _ _; refine ⟨rfl,.refl _,posted relay,fun h => Or.inl h,fun h => Or.inl h,id,?_⟩
    cases n with
    | zero => exact ⟨rfl,rfl,rfl,rfl,id⟩
    | succ n => intro _ _ _ _; exact ⟨rfl,rfl,rfl,id⟩

end EulerianLE.LapScript

namespace EulerianLE.LapScript
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {relay : Bool} {n : ℕ}

/-- Both peeks and singleton takes include the incoming port. The same
argument works on a one-pair ring. -/
private theorem ports (i j : Fin d) : ∀ p ∈ ({i,j} : Finset (Fin d)), p = i ∨ p = j := by simp

private theorem participant (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j false relay (n+9) 2 2 (bare relay) [.code (Call a i j false)] := by
  intro z _ _ _; refine ⟨rfl,.refl _,bare relay,fun h => Or.inl h,by simp [bare],id,?_⟩
  intro z _ _ _; refine ⟨rfl,by simp,ports _ _,by decide,rfl,fun h _ => h,rfl,rfl,held relay,id,rfl,fun _ => rfl,?_⟩
  change Script i j false relay (n+7) 2 2 (held relay) (AtOR a i j (if i = j ∨ false = false then .f1 i else .p11))
  rw [if_pos (Or.inr rfl)]
  intro z _ _ _; refine ⟨rfl,by simp,by simp,by decide,rfl,fun h _ => h,rfl,rfl,bare relay,id,rfl,by simp [bare],?_⟩
  intro z _ _ _; simp only [AtOR,bstep,orStep,BStep.takeAt,BStep.sendAt,if_true,Rule]
  refine ⟨trivial,trivial,trivial,fun _ => le_rfl,bare relay,id,rfl,rfl,?_⟩
  intro z _ _ _; refine ⟨rfl,by simp,ports _ _,by decide,rfl,fun h _ => h,rfl,rfl,bare relay,id,rfl,by simp [bare],?_⟩
  intro z _ _ _; simp only [AtOR,bstep,orStep,BStep.sendAt,if_true,Rule]
  exact ⟨trivial,trivial,trivial,fun _ => le_rfl,bare relay,id,rfl,rfl,endLine ends⟩

private theorem initiator (i j : Fin d) :
    Script i j true false (n+9) 2 2 (bare false) [.code (.orCall .initiator i j (Finish (i,j)))] := by
  intro z _ _ _; refine ⟨rfl,.refl _,bare false,fun h => Or.inl h,by simp [bare],id,?_⟩
  intro z _ _ _; refine ⟨rfl,rfl,rfl,by simp,bare false,id,rfl,rfl,?_⟩
  intro z _ _ _; refine ⟨rfl,by simp,ports _ _,by decide,rfl,by simp,rfl,rfl,held false,id,rfl,fun _ => rfl,?_⟩
  change Script i j true false (n+6) 2 3 (held false) (AtOR (i,j) i j (if i = i then .i6 else .i11))
  rw [if_pos rfl]
  intro z _ _ _; refine ⟨rfl,by simp,by simp,by decide,rfl,by simp,rfl,rfl,bare false,id,rfl,by simp [bare],?_⟩
  intro z _ _ _; refine ⟨rfl,rfl,rfl,by simp,bare false,id,rfl,rfl,?_⟩
  intro z _ _ _; exact ⟨rfl,by simp,by simp,by change 3 < 4; decide,rfl,by simp,rfl,rfl,bare false,id,rfl,by simp [bare],endLine (Or.inl rfl)⟩

def checkCode (j : Fin d) (a : Fin d × Fin d) : Code d (Store d) :=
  .orCall (if some a.2 = some j then .initiator else .participant false) a.1 a.2 (Finish a)

theorem launchCheck (ne : i ≠ j) (r : Fin d) : Script i j (decide (j = r)) false 9 2 2 (bare false) [.code (checkCode r (i,j))] := by
  by_cases e : j = r
  · subst r; simpa [checkCode] using (initiator (n := 0) i j)
  · simpa [checkCode,e,Call] using (participant (n := 0) (relay := false) ne (a := (i,j)) (Or.inl rfl))

end EulerianLE.LapScript

namespace EulerianLE.LapScript
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d}

private def readBit (a : Fin d × Fin d) (i j p : Fin d) : Code d (Store d) := .get fun c =>
  Call a i j (decide (p = i) && c.store.pi.any fun b => decide (c.store.qcls b.1 ≠ .nonCounting))

private theorem double (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j false true 12 2 2 (bare false) [.code (.set (setQcls a .nonCounting) (.waitAt 1 {i,j} (readBit a i j)))] := by
  intro z _ _ _
  have keep : Keeps z.store (setQcls a .nonCounting z.store) := by
    refine ⟨rfl,?_,fun _ => id⟩; intro p hp
    simp only [setQcls,Function.update_apply]; split_ifs <;> first | rfl | exact hp
  refine ⟨rfl,keep,bare true,fun _ => Or.inr ?_,by simp [bare],id,?_⟩
  · change Classified i j (setQcls a .nonCounting z.store)
    rcases ends with rfl|rfl <;> simp [Classified,setQcls,Function.update]
  · intro c _ _ _; refine ⟨rfl,by simp,ports _ _,by decide,rfl,fun h _ => h,rfl,rfl,held true,id,rfl,fun _ => rfl,?_⟩
    intro w _ _ ok; refine ⟨rfl,.refl _,bare true,fun h => Or.inl h,by simp [bare],by simp [bare],?_⟩
    have zero := ok rfl rfl le_rfl; unfold QuietBits at zero
    simp only [zero,Bool.and_false]; exact participant (n := 0) ne ends

private def classify (i j : Fin d) : Code d (Store d) := .get fun c =>
  if c.sig i = 1 ∧ c.sig j = 1 then .set (setQcls (i,j) .counting) (Call (i,j) j i false)
  else
    let cw := if c.sig i = 2 then i else j
    .set (setQcls (i,j) .nonCounting) <| .waitAt 1 {i,j} (readBit (i,j) (if cw=i then j else i) cw)

private def fwd (i j : Fin d) (b : Code d (Store d)) : Code d (Store d) :=
  .consumeAt {i,j} fun p => .send (if p=i then j else i) b

private theorem forward {b : Code d (Store d)} {n k : ℕ} (ne : i ≠ j) (small : k < 2)
    (ends : a = (i,j) ∨ a = (j,i)) (next : Script i j false true n (k+1) (k+1) (bare false) [.code b]) :
    Script i j false true (n+2) k k (bare false) [.code (fwd a.1 a.2 b)] := by
  intro z _ _ _
  refine ⟨rfl,?_,?_,by omega,rfl,fun _ h => (small.not_ge h).elim,rfl,rfl,bare false,id,rfl,by simp [bare],?_⟩
  · rcases ends with rfl|rfl <;> simp
  · rcases ends with rfl|rfl <;> simp [or_comm]
  · change Script i j false true (n+1) (k+1) k (bare false) [.code (.send (if i = a.1 then a.2 else a.1) b)]
    have eq : (if i = a.1 then a.2 else a.1) = j := by rcases ends with rfl|rfl <;> simp [ne]
    rw [eq]; intro w _ _ _; exact ⟨rfl,rfl,rfl,fun _ => le_rfl,bare false,id,rfl,rfl,next⟩

theorem launchRelay (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j false true 17 0 0 (bare false) [.code (relayBranch a)] := by
  change Script i j false true 17 0 0 (bare false) [.code (fwd a.1 a.2 (fwd a.1 a.2 (classify a.1 a.2)))]
  refine forward ne (by decide) ends (forward ne (by decide) ends ?_)
  intro z hi hj _; refine ⟨rfl,.refl _,bare false,fun h => Or.inl h,by simp [bare],id,?_⟩
  rcases ends with rfl|rfl
  · simpa [hi,hj,ne.symm] using (double ne (Or.inl rfl))
  · simpa [hi,hj,Finset.pair_comm j i] using (double ne (Or.inr rfl))

end EulerianLE.LapScript

namespace EulerianLE.LapScript
open PairFrame
variable {d : ℕ} {i j p : Fin d} {init relay : Bool} {q r s : Fin d → ℕ}
    {st st' : St d} {c z : Env d}

/-- Counts include the two probe pulses, not just the OR traffic. -/
structure Cell (i j : Fin d) (init relay : Bool) (q r s : Fin d → ℕ) (store : Store d) (st : St d) : Prop where
  unused : s i = 0
  paid : init = false → s j ≤ r i
  line : ∃ n b, Script i j init relay n (r i) (s j) b st ∧ b.Holds i j store (q i)

theorem move {q' r' s' : Fin d → ℕ} {v w : Store d} (h : Cell i j init relay q r s v st)
    (fr : Keeps v w) (qi : q i ≤ q' i) (ri : r' i = r i) (si : s' i = s i) (sj : s' j = s j) :
    Cell i j init relay q' r' s' w st := by
  obtain ⟨n,b,sc,cl,out,held⟩ := h.line
  refine ⟨si.trans h.unused,by rw [sj,ri]; exact h.paid,n,b,by rwa [ri,sj],?_,?_,fun e => (held e).trans_le qi⟩
  · exact fun e => ⟨fr.cls _ (cl e).1,fr.cls _ (cl e).2⟩
  · exact fun e => ⟨fr.out _ (out e).1,fr.out _ (out e).2⟩

def BitsOK (relay : Bool) (q r : Fin d → ℕ) (c : Env d) := relay = true → ∀ p, 2 < q p + r p → QuietBits c.store

private theorem observe (h : Cell i j init relay q r s c.store st) (sig : c.sig = s) (bits : BitsOK relay q r c) :
    ∃ n b, Rule i j init relay (Script i j init relay n) (r i) (s j) b c (bstep c st) ∧ b.Holds i j c.store (q i) := by
  obtain ⟨n,b,sc,holds⟩ := h.line
  cases n with
  | zero => obtain ⟨rfl,v⟩ := sc; exact ⟨0,b,v,holds⟩
  | succ n =>
    refine ⟨n,b,sc c ((congrFun sig _).trans h.unused) (congrFun sig _) ?_,holds⟩
    intro rel e le; have := holds.2.2 e; exact bits rel i (by omega)

theorem tau (h : Cell i j init relay q r s c.store st) (sig : c.sig = s) (bits : BitsOK relay q r c)
    (eq : bstep c st = .tau z st') : Keeps c.store z.store ∧ z.sig = s ∧ Cell i j init relay q r s z.store st' := by
  obtain ⟨n,b,row,cl,out,res⟩ := observe h sig bits; rw [eq] at row
  obtain ⟨e,fr,a,cls,wrote,held,sc⟩ := row
  refine ⟨fr,e.trans sig,h.unused,h.paid,n,a,sc,?_,?_,fun k => res (held k)⟩
  · intro k; rcases cls k with y|y; exact ⟨fr.cls _ (cl y).1,fr.cls _ (cl y).2⟩; exact y
  · intro k; rcases wrote k with y|y; exact ⟨fr.out _ (out y).1,fr.out _ (out y).2⟩; exact y

theorem send (ne : i ≠ j) (h : Cell i j init relay q r s c.store st) (sig : c.sig = s) (bits : BitsOK relay q r c)
    (eq : bstep c st = .send p z st') : p = j ∧ z.store = c.store ∧ z.sig = Function.update s p (s p + 1) ∧
      Cell i j init relay q r (Function.update s p (s p + 1)) z.store st' := by
  obtain ⟨n,b,row,cl,_⟩ := observe h sig bits; rw [eq] at row
  obtain ⟨rfl,store,e,paid,a,cls,out,res,sc⟩ := row
  refine ⟨rfl,store,by rw [e,sig],?_,?_,n,a,?_,?_⟩
  · simpa [ne] using h.unused
  · simpa using paid
  · simpa using sc
  · rw [store]; exact ⟨fun k => cl (cls k),by simp [out],by simp [res]⟩

theorem test {g f} (h : Cell i j init relay q r s c.store st) (sig : c.sig = s) (bits : BitsOK relay q r c)
    (eq : bstep c st = .block g f) (mem : p ∈ g.ports) (pos : 0 < q p) (rev : q j = 0) :
    p = i ∧ (f p).1.store = c.store ∧ (f p).1.sig = s ∧
      Cell i j init relay (if g.take then Function.update q p (q p-1) else q)
        (if g.take then Function.update r p (r p+1) else r) s (f p).1.store (f p).2 := by
  obtain ⟨n,b,row,cl,_⟩ := observe h sig bits; rw [eq] at row
  obtain ⟨_,_,ports,_,_,_,store,e,a,cls,out,res,sc⟩ := row
  have ep := (ports p mem).resolve_right (by rintro rfl; omega); subst p
  refine ⟨rfl,store,e.trans sig,h.unused,?_,n,a,?_,?_,by simp [out],?_⟩
  · intro no; have := h.paid no; cases g.take <;> simp_all only [Bool.false_eq_true,↓reduceIte,Function.update_self] <;> omega
  · cases ht : g.take <;> simp [ht] at sc ⊢ <;> exact sc
  · rw [store]; exact fun k => cl (cls k)
  · intro k; simpa [res k] using pos

end EulerianLE.LapScript

namespace EulerianLE.LapScript
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {i j : Fin d} {init relay : Bool} {q r s : Fin d → ℕ}
    {st : St d} {c : Env d}

structure Still (init : Bool) (k l q : ℕ) : Prop where
  follow : ∀ n ≤ 4, n ≤ q + k → n ≤ l
  advance : init = true → ∀ n < 4, n ≤ q + k → n+1 ≤ l
  four : 4 ≤ q + k → 4 ≤ k

theorem full (init : Bool) (q : ℕ) : Still init 4 4 q := by constructor <;> intros <;> omega

theorem idle (h : Cell i j init relay q r s c.store st) (sig : c.sig = s) (bits : BitsOK relay q r c)
    (off : bstep c st = .finished ∨ ∃ g f, bstep c st = .block g f ∧ ∀ p ∈ g.ports, q p < max g.need 1) :
    Still init (r i) (s j) (q i) ∧ (relay = true → 2 ≤ r i → Classified i j c.store) ∧
    (4 ≤ r i → bstep c st = .finished) := by
  obtain ⟨n,b,row,cl,out,_⟩ := observe h sig bits
  rcases off with e | ⟨g,f,e,absent⟩
  · rw [e] at row; obtain ⟨rc,ss,_,cls⟩ := row
    exact ⟨by rw [rc,ss]; exact full _ _,fun x _ => cl (cls x),fun _ => e⟩
  · rw [e] at row; obtain ⟨need,mem,_,small,eq,cls,_⟩ := row
    have zero := absent i mem; rw [need] at zero
    refine ⟨?_,fun x y => cl (cls x y),fun x => (small.not_ge x).elim⟩
    cases init <;> simp at eq <;> constructor <;> intros <;> first | contradiction | omega

theorem finished (h : Cell i j init relay q r s c.store st) (sig : c.sig = s) (bits : BitsOK relay q r c)
    (off : bstep c st = .finished) : r i = 4 ∧ s j = 4 ∧ Written i j c.store := by
  obtain ⟨n,b,row,_,out,_⟩ := observe h sig bits
  rw [off] at row; exact ⟨row.1,row.2.1,out row.2.2.1⟩

private theorem checkBound (j : Fin d) (a : Fin d × Fin d) : Bounded 9 [.code (checkCode j a)] := by
  unfold checkCode; split
  · intro c; apply orBound a.1 a.2 _ _ 2 _ .i3; intro o x y z; rfl
  · intro c; apply orBound a.1 a.2 _ _ 2 _ (.p3 false); intro o x y z; rfl

theorem checkCapacity (j : Fin d) (as : Pairs d) :
    Capacity ((as.map (checkCode j)).map fun b => [.code b]) (9 * as.length) := by
  induction as with
  | nil => exact .nil
  | cons a as ih => simpa [Nat.mul_add,Nat.add_comm] using Capacity.cons (checkBound j a) ih

end EulerianLE.LapScript

namespace EulerianLE.LapScript
open PairFrame ChunkParallel
variable {d : ℕ}
abbrev Pair (d : ℕ) := Fin d × Fin d
structure Plan (d : ℕ) where
  pairs : Pairs d
  relay : Bool
  incoming : Pair d → Fin d
  outgoing : Pair d → Fin d
  init : Fin d → Bool
  perm : IsPairing pairs
  sides : ∀ a ∈ pairs, a = (incoming a,outgoing a) ∨ a = (outgoing a,incoming a)
  diff : ∀ a ∈ pairs, incoming a ≠ outgoing a

variable {L : Plan d} {q r s : Fin d → ℕ} {c z : Env d} {bs : List (St d)} {n : ℕ}

structure Group (L : Plan d) (q r s : Fin d → ℕ) (c : Env d) (bs : List (St d)) : Prop where
  sig : c.sig = s
  pi : c.store.pi = L.pairs
  len : bs.length = L.pairs.length
  rows : ∀ (n : ℕ) a, L.pairs[n]? = some a → ∃ u, bs[n]? = some u ∧
    Cell (L.incoming a) (L.outgoing a) (L.init (L.outgoing a)) L.relay q r s c.store u

theorem atPick {u : St d} (h : Group L q r s c bs) (sel : bs[n]? = some u) :
    ∃ a, L.pairs[n]? = some a ∧ Cell (L.incoming a) (L.outgoing a) (L.init (L.outgoing a)) L.relay q r s c.store u := by
  have small : n < L.pairs.length := h.len ▸ (List.getElem?_eq_some_iff.mp sel).choose
  have e := List.getElem?_eq_getElem small
  obtain ⟨v,eq,row⟩ := h.rows _ _ e; rw [sel] at eq; cases eq; exact ⟨_,e,row⟩

private theorem separate {k : ℕ} {a b : Pair d} (ha : L.pairs[n]? = some a) (hb : L.pairs[k]? = some b) (ne : k ≠ n) :
    L.incoming b ≠ L.incoming a ∧ L.incoming b ≠ L.outgoing a ∧
    L.outgoing b ≠ L.incoming a ∧ L.outgoing b ≠ L.outgoing a := by
  have aa := L.sides a (List.mem_of_getElem? ha); have bb := L.sides b (List.mem_of_getElem? hb)
  obtain ⟨u,v⟩ := b
  have eq := PairFocus.separated (L.perm.nodup_iff.mpr (List.nodup_finRange _)) hb ha ne.symm
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at eq
  grind

theorem give {q' : Fin d → ℕ} (h : Group L q r s c bs) (mono : ∀ i, q i ≤ q' i) : Group L q' r s c bs := by
  refine ⟨h.sig,h.pi,h.len,?_⟩; intro k b hb
  obtain ⟨u,e,row⟩ := h.rows k b hb
  exact ⟨u,e,move row (.refl _) (mono _) rfl rfl rfl⟩

private theorem changeOne {a : Pair d} {v : St d} {q' r' s' : Fin d → ℕ} (h : Group L q r s c bs)
    (ha : L.pairs[n]? = some a) (fr : Keeps c.store z.store) (sig : z.sig = s')
    (away : ∀ p, p ≠ L.incoming a → p ≠ L.outgoing a → q p ≤ q' p ∧ r' p = r p ∧ s' p = s p)
    (here : Cell (L.incoming a) (L.outgoing a) (L.init (L.outgoing a)) L.relay q' r' s' z.store v) :
    Group L q' r' s' z (bs.set n v) := by
  refine ⟨sig,fr.pi.trans h.pi,by simp [h.len],?_⟩; intro k b hb
  obtain ⟨u,sel,row⟩ := h.rows k b hb
  by_cases e : k = n
  · subst k; rw [ha] at hb; cases hb
    exact ⟨v,by simp [(List.getElem?_eq_some_iff.mp sel).choose],here⟩
  · obtain ⟨ii,ij,ji,jj⟩ := separate ha hb e
    obtain ⟨qi,ri,si⟩ := away _ ii ij
    exact ⟨u,by simpa [List.getElem?_set,e,Ne.symm e] using sel,move row fr qi ri si (away _ ji jj).2.2⟩

theorem updateTau {v : St d} (h : Group L q r s c bs) (bits : BitsOK L.relay q r c) (pick : Pick c bs n (.tau z v)) :
    Keeps c.store z.store ∧ Group L q r s z (bs.set n v) := by
  obtain ⟨u,sel,eq⟩ := pick; obtain ⟨a,ha,row⟩ := atPick h sel
  obtain ⟨fr,sig,next⟩ := tau row h.sig bits eq
  exact ⟨fr,changeOne h ha fr sig (fun _ _ _ => ⟨le_rfl,rfl,rfl⟩) next⟩

theorem updateSend {v : St d} {p} (h : Group L q r s c bs) (bits : BitsOK L.relay q r c) (pick : Pick c bs n (.send p z v)) :
    Keeps c.store z.store ∧ Group L q r (Function.update s p (s p+1)) z (bs.set n v) := by
  obtain ⟨u,sel,eq⟩ := pick; obtain ⟨a,ha,row⟩ := atPick h sel
  obtain ⟨rfl,store,sig,next⟩ := send (L.diff a (List.mem_of_getElem? ha)) row h.sig bits eq
  have fr : Keeps c.store z.store := store.symm ▸ Keeps.refl _
  exact ⟨fr,changeOne h ha fr sig (fun _ _ ne => ⟨le_rfl,rfl,Function.update_of_ne ne _ _⟩) next⟩

theorem updateTest {g f p} (h : Group L q r s c bs) (bits : BitsOK L.relay q r c) (no : ∀ a ∈ L.pairs, q (L.outgoing a) = 0)
    (pick : Pick c bs n (.block g f)) (mem : p ∈ g.ports) (pos : 0 < q p) :
    Keeps c.store (f p).1.store ∧ Group L (if g.take then Function.update q p (q p-1) else q)
      (if g.take then Function.update r p (r p+1) else r) s (f p).1 (bs.set n (f p).2) := by
  obtain ⟨u,sel,eq⟩ := pick; obtain ⟨a,ha,row⟩ := atPick h sel
  obtain ⟨rfl,store,sig,next⟩ := test row h.sig bits eq mem pos (no a (List.mem_of_getElem? ha))
  have fr : Keeps c.store (f (L.incoming a)).1.store := by rw [store]; exact .refl _
  refine ⟨fr,changeOne h ha fr sig ?_ next⟩
  intro i ne _; cases g.take <;> simp [ne]

end EulerianLE.LapScript

namespace EulerianLE.LapScript
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d}

abbrev Machine (code : Code d (Store d)) (x : ChunkIO d) := code.prog (Store.fresh x) PairParallel.Out
variable {c z : LConfig (Machine code x)} {ctx : Env d} {bs : List (St d)} {main : St d}

def Counts (L : Plan d) (s r : Fin d → ℕ) := ∀ a ∈ L.pairs,
  s (L.incoming a) = 0 ∧ s (L.outgoing a) = 4 ∧ r (L.incoming a) = 4

def Signed (L : Plan d) (ctx : Env d) := ctx.store.pi = L.pairs ∧ ∀ a ∈ L.pairs, Written a.1 a.2 ctx.store

theorem join (h : Group L c.queue c.consumed c.sent ctx bs) (bits : BitsOK L.relay c.queue c.consumed ctx)
    (empty : ∀ u ∈ bs, u = []) : Counts L c.sent c.consumed ∧ Signed L ctx := by
  have done (a) (ha : a ∈ L.pairs) : c.sent (L.incoming a) = 0 ∧ c.sent (L.outgoing a) = 4 ∧
      c.consumed (L.incoming a) = 4 ∧ Written a.1 a.2 ctx.store := by
    obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨u,sel,row⟩ := h.rows n a (by simp [lt,eq]); obtain rfl := empty u (List.mem_of_getElem? sel)
    obtain ⟨r,s,w⟩ := finished row h.sig bits rfl
    refine ⟨row.unused,s,r,?_⟩
    rcases L.sides a ha with e|e
    · exact (congrArg (fun p : Pair d => Written p.1 p.2 ctx.store) e).mpr w
    · exact (congrArg (fun p : Pair d => Written p.1 p.2 ctx.store) e).mpr (And.symm w)
  refine ⟨?_,h.pi,fun a ha => (done a ha).2.2.2⟩
  intro a ha; obtain ⟨v,g,w,_⟩ := done a ha; exact ⟨v,g,w⟩

theorem advance {N} (hs : c.status = .running ⟨ctx,main,some bs⟩)
    (h : Group L c.queue c.consumed c.sent ctx bs) (bits : BitsOK L.relay c.queue c.consumed ctx)
    (no : ∀ a ∈ L.pairs, c.queue (L.outgoing a) = 0) (cap : Capacity bs N) (op : c.opStep = some z) :
    (z.status = .running ⟨ctx,main,none⟩ ∧ Counts L z.sent z.consumed ∧ Signed L ctx) ∨
    ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Keeps ctx.store ctx'.store ∧
      Group L z.queue z.consumed z.sent ctx' bs' ∧ Capacity bs' M := by
  let st : (Machine code x).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs PairParallel.Out ((Machine code x).step st) := dispatch ..
  have next := BranchProgress.advance (code := code) (s₀ := Store.fresh x) (out := PairParallel.Out) cap hs op
  simp only [LConfig.opStep,hs] at op; generalize hi : (Machine code x).step st = instr at ins op
  cases ins with
  | join empty => cases Option.some.inj op; exact Or.inl ⟨rfl,join h bits empty⟩
  | halt _ _ => cases Option.some.inj op; rcases next with h|⟨_,_,_,_,h,_⟩ <;> cases h
  | tau a w t pick =>
    obtain ⟨m,lt,cap'⟩ := tauLess cap pick; obtain ⟨fr,y⟩ := updateTau h bits pick
    cases Option.some.inj op; exact Or.inr ⟨m,lt,w,_,rfl,fr,y,cap'⟩
  | send a p w t pick =>
    obtain ⟨m,lt,cap'⟩ := sendLess cap pick; obtain ⟨fr,y⟩ := updateSend h bits pick
    cases Option.some.inj op; exact Or.inr ⟨m,lt,w,_,rfl,fr,y,cap'⟩
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨u,g,p⟩ := triple; obtain ⟨mem,a,f,pick,hsc⟩ := win _ _ _ _ hf
      obtain ⟨m,lt,cap'⟩ := testLess cap pick mem
      obtain ⟨fr,y⟩ := updateTest h bits no pick mem (PairParallel.positive hf)
      cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;> right <;> refine ⟨m,lt,_,_,rfl,fr,?_,cap'⟩ <;>
        simpa [ht] using y

theorem stopped (hs : c.status = .running ⟨ctx,main,some bs⟩)
    (h : Group L c.queue c.consumed c.sent ctx bs) (bits : BitsOK L.relay c.queue c.consumed ctx)
    (off : c.enabled = false) :
    (∀ a ∈ L.pairs, Still (L.init (L.outgoing a)) (c.consumed (L.incoming a)) (c.sent (L.outgoing a)) (c.queue (L.incoming a))) ∧
    (L.relay = true → (∀ a ∈ L.pairs, 2 ≤ c.consumed (L.incoming a)) → QuietBits ctx.store) ∧
    ¬ (∀ a ∈ L.pairs, 4 ≤ c.consumed (L.incoming a)) := by
  simp only [LConfig.enabled,hs] at off
  cases ins : (Machine code x).step ⟨ctx,main,some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step PairParallel.Out ⟨ctx,main,some bs⟩ = .test gs fl sc at ins
  have rows (a) (ha : a ∈ L.pairs) :
      Still (L.init (L.outgoing a)) (c.consumed (L.incoming a)) (c.sent (L.outgoing a)) (c.queue (L.incoming a)) ∧
      (L.relay = true → 2 ≤ c.consumed (L.incoming a) → ctx.store.qcls a.1 = .nonCounting) := by
    obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨u,sel,row⟩ := h.rows n a (by simp [lt,eq])
    have blocked : bstep ctx u = .finished ∨ ∃ g f, bstep ctx u = .block g f ∧ ∀ p ∈ g.ports, c.queue p < max g.need 1 := by
      by_cases done : bstep ctx u = .finished
      · exact Or.inl done
      obtain ⟨g,f,eq,hg⟩ := testCovers ins (show Pick ctx bs n (bstep ctx u) from ⟨u,sel,rfl⟩) done
      right; refine ⟨g,f,eq,?_⟩; intro p mem; by_contra! full
      have hit := readyGuard g hg c.queue p mem full 0
      cases he : fireFrom c.queue gs 0 with
      | none => contradiction
      | some _ => simp [he] at off
    obtain ⟨st,cls,_⟩ := idle row h.sig bits blocked
    refine ⟨st,fun r k => ?_⟩; obtain ⟨l,u⟩ := cls r k
    rcases L.sides a ha with e|e
    · exact (congrArg (fun p : Pair d => ctx.store.qcls p.1 = .nonCounting) e).mpr l
    · exact (congrArg (fun p : Pair d => ctx.store.qcls p.1 = .nonCounting) e).mpr u
  refine ⟨fun a ha => (rows a ha).1,?_,?_⟩
  · intro rel full; unfold QuietBits; rw [h.pi]; apply List.any_eq_false.mpr; intro a ha
    simp [(rows a ha).2 rel (full a ha)]
  · intro full
    obtain ⟨g,_,a,f,u,sel,eq⟩ := waiting ctx main bs PairParallel.Out ins
    obtain ⟨b,hb,row⟩ := atPick h sel
    obtain ⟨_,_,r,_⟩ := observe row h.sig bits; rw [eq] at r
    exact r.2.2.2.1.not_ge (full b (List.mem_of_getElem? hb))

end EulerianLE.LapScript

namespace EulerianLE.LapScript
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d}

abbrev Text (d : ℕ) := Code d (Store d)
abbrev State (d : ℕ) := RunState d (Store d)

def answer (relay : Bool) := if relay then Result.nonLeader else Result.leader
private def writeResult (relay : Bool) : Text d := .set (fun s => {s with result := answer relay}) .halt
private def checkLast : Text d := .get fun c => if c.store.cgl then writeResult false else .done
private def relayLast : Text d := .get fun c => if c.store.term then writeResult true else .done
private def exitCode (relay : Bool) : Text d := if relay then .set afterRelay relayLast
  else .set (fun s => {s with cgl := allZero s}) checkLast

private theorem zero {ctx : Env d} (sign : Signed L ctx) : allZero ctx.store = true := by
  apply List.all_eq_true.mpr; intro a ha; rw [sign.1] at ha; exact decide_eq_true (sign.2 _ ha).1

private theorem decideTrue {ctx : Env d} (sign : Signed L ctx) :
    afterRelay ctx.store = {ctx.store with term := true} := by
  have no : ctx.store.pi.find? (fun a => decide (ctx.store.qout a.1 = some (.one true))) = none := by
    apply List.find?_eq_none.mpr; intro a ha; rw [sign.1] at ha; simp [(sign.2 _ ha).1]
  simp [afterRelay,no,zero sign]

/-- A short deterministic tail; the final running store is the witness for
all local zero results, including at a physical node with several pairs. -/
inductive Tail (L : Plan d) : State d → ℕ → Prop where
  | halt (ctx : Env d) (sign : Signed L ctx) (ok : ctx.store.result = answer L.relay) :
      Tail L ⟨ctx,[.code .halt],none⟩ 1
  | tau {st z n} (op : RunState.step PairParallel.Out st = .tau z) (next : Tail L z n) : Tail L st (n+1)

private theorem tail {ctx : Env d} (sign : Signed L ctx) : Tail L ⟨ctx,[.code (exitCode L.relay)],none⟩ 4 := by
  cases eq : L.relay with
  | false =>
    let w : Env d := {ctx with store := {ctx.store with cgl := true}}
    let z : Env d := {w with store := {w.store with result := .leader}}
    refine .tau (z := ⟨w,[.code checkLast],none⟩) ?_ (.tau (z := ⟨w,[.code (writeResult false)],none⟩) rfl
      (.tau (z := ⟨z,[.code .halt],none⟩) rfl (.halt _ ⟨sign.1,sign.2⟩ (by rw [eq]; rfl))))
    simp [RunState.step,bstep,exitCode,w,zero sign]
  | true =>
    let w : Env d := {ctx with store := {ctx.store with term := true}}
    let z : Env d := {w with store := {w.store with result := .nonLeader}}
    refine .tau (z := ⟨w,[.code relayLast],none⟩) ?_ (.tau (z := ⟨w,[.code (writeResult true)],none⟩) rfl
      (.tau (z := ⟨z,[.code .halt],none⟩) rfl (.halt _ ⟨sign.1,sign.2⟩ (by rw [eq]; rfl))))
    simp [RunState.step,bstep,exitCode,w,decideTrue sign]

def Debt (L : Plan d) (s r : Fin d → ℕ) := ∀ a ∈ L.pairs, s (L.incoming a) = 0 ∧
  (L.init (L.outgoing a) = false → s (L.outgoing a) ≤ r (L.incoming a))

def Clear (L : Plan d) (ctx : Env d) := L.relay = true → QuietBits ctx.store

/-- Prefix ends at the precise fork. Counters are physical throughout. -/
inductive Start (L : Plan d) (s r : Fin d → ℕ) : State d → ℕ → Prop where
  | fork {st} (ctx : Env d) (bs : List (St d)) {n} (cap : Capacity bs n)
      (op : RunState.step PairParallel.Out st = .tau ⟨ctx,[.code (exitCode L.relay)],some bs⟩)
      (start : ∀ q, Group L q r s ctx bs) : Start L s r st (n+6)
  | tau {st z n} (op : RunState.step PairParallel.Out st = .tau z) (next : Start L s r z n) : Start L s r st (n+1)

/-- `sealed` switches on exactly at the global probe cut. At the cut,
non-Check nodes must be disabled, and all relay flags have been written. -/
inductive Stage (L : Plan d) (sealed : Bool) (c : LConfig (Machine code x)) : ℕ → Prop where
  | asleep {n} (hs : c.status = .asleep) (no : sealed = false) (zero : ∀ i, c.consumed i = 0) (debt : Debt L c.sent c.consumed)
      (start : Start L c.sent c.consumed (Machine code x).init n) : Stage L sealed c 0
  | pre {st n} (hs : c.status = .running st) (debt : Debt L c.sent c.consumed)
      (no : sealed = true → L.relay = false) (start : Start L c.sent c.consumed st n) : Stage L sealed c n
  | par {ctx bs n} (hs : c.status = .running ⟨ctx,[.code (exitCode L.relay)],some bs⟩)
      (h : Group L c.queue c.consumed c.sent ctx bs) (ok : sealed = true → Clear L ctx)
      (cap : Capacity bs n) : Stage L sealed c (n+5)
  | exit {st n} (hs : c.status = .running st) (cnt : Counts L c.sent c.consumed) (tail : Tail L st n) : Stage L sealed c n
  | done {y} (hs : c.status = .completed y) (cnt : Counts L c.sent c.consumed) (out : y.1 = answer L.relay) : Stage L sealed c 0

end EulerianLE.LapScript

namespace EulerianLE.LapScript
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d}
    {c z : LConfig (Machine code x)} {N : ℕ} {sealed : Bool}

structure Safe (L : Plan d) (sealed : Bool) (c : LConfig (Machine code x)) : Prop where
  rev : ∀ a ∈ L.pairs, c.queue (L.outgoing a) = 0
  pre : sealed = false → ∀ p, c.queue p + c.consumed p ≤ 2

theorem bits {ctx : Env d} (safe : Safe L sealed c) (h : sealed = true → Clear L ctx) :
    BitsOK L.relay c.queue c.consumed ctx := by
  intro rel p high; cases e : sealed
  · exact ((safe.pre e p).not_gt high).elim
  · exact h e rel

private theorem clearStep {v w : Env d} (fr : Keeps v.store w.store) (h : Clear L v) : Clear L w := by
  intro rel; have prev := List.any_eq_false.mp (h rel)
  unfold QuietBits; rw [fr.pi]; apply List.any_eq_false.mpr
  intro a ha; have ok := prev a ha; simp at ok; simp [fr.cls a.1 ok]

def Witness (L : Plan d) (c : LConfig (Machine code x)) :=
  ∃ st, c.status = .running st ∧ Signed L (st : State d).ctx ∧ Counts L c.sent c.consumed

theorem step (h : Stage L sealed c N) (safe : Safe L sealed c) (op : c.opStep = some z) :
    (∃ M < N, Stage L sealed z M) ∧ ((z.status.isDone = true) → Witness L c) := by
  cases h with
  | asleep hs _ _ _ _ | done hs _ _ => simp [LConfig.opStep,hs] at op
  | pre hs debt no start =>
    rw [LConfig.opStep,hs] at op
    cases start with
    | tau ins next =>
      simp only [Machine,Code.prog,ins] at op; cases Option.some.inj op
      exact ⟨⟨_,Nat.lt_succ_self _,.pre rfl debt no next⟩,by simp [Status.isDone]⟩
    | fork ctx bs cap ins group =>
      simp only [Machine,Code.prog,ins] at op; cases Option.some.inj op
      exact ⟨⟨_,Nat.lt_succ_self _,.par rfl (group _) (fun h r => (Bool.false_ne_true ((no h).symm.trans r)).elim) cap⟩,by simp [Status.isDone]⟩
  | par hs g ok cap =>
    rcases advance hs g (bits safe ok) safe.rev cap op with ⟨eq,cnt,sign⟩ | ⟨m,lt,w,b,eq,fr,g',cap'⟩
    · exact ⟨⟨4,by omega,.exit eq cnt (tail sign)⟩,by simp [eq,Status.isDone]⟩
    · exact ⟨⟨m+5,by omega,.par eq g' (fun e => clearStep fr (ok e)) cap'⟩,by simp [eq,Status.isDone]⟩
  | exit hs cnt last =>
    rw [LConfig.opStep,hs] at op
    cases last with
    | tau ins next =>
      simp only [Machine,Code.prog,ins] at op; cases Option.some.inj op
      exact ⟨⟨_,Nat.lt_succ_self _,.exit rfl cnt next⟩,by simp [Status.isDone]⟩
    | halt ctx sign ans =>
      change some _ = some z at op; cases Option.some.inj op
      exact ⟨⟨0,by decide,.done rfl cnt ans⟩,fun _ => ⟨_,hs,sign,cnt⟩⟩

theorem stable (h : Stage L sealed c N) (safe : Safe L sealed c) (op : LStep _ c z) : ∃ M, Stage L sealed z M := by
  cases op with
  | op _ eq => obtain ⟨⟨m,_,h⟩,_⟩ := step h safe eq; exact ⟨m,h⟩
  | deliver p _ =>
    cases h with
    | asleep hs no zero debt st => exact ⟨_,.asleep hs no zero debt st⟩
    | pre hs debt no st => exact ⟨_,.pre hs debt no st⟩
    | par hs g ok cap =>
      refine ⟨_,.par hs (give g ?_) ok cap⟩
      intro i; change c.queue i ≤ Function.update c.queue p (c.queue p + 1) i
      by_cases e : i = p <;> simp [e]
    | exit hs cnt tail => exact ⟨_,.exit hs cnt tail⟩
    | done hs cnt out => exact ⟨_,.done hs cnt out⟩
  | wake hw =>
    cases h with
    | asleep _ no _ debt st => exact ⟨_,.pre rfl debt (by simp [no]) st⟩
    | _ => simp_all

theorem debt (h : Stage L sealed c N) : Debt L c.sent c.consumed := by
  cases h with
  | asleep _ _ _ b _ | pre _ b _ _ => exact b
  | par _ g _ _ =>
    intro a ha; obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨_,_,row⟩ := g.rows n a (by simp [lt,eq]); exact ⟨row.unused,row.paid⟩
  | exit _ cnt _ | done _ cnt _ =>
    intro a ha; obtain ⟨no,s,r⟩ := cnt a ha; exact ⟨no,by simp [s,r]⟩

theorem initialOff (h : Stage L false c N) (small : Safe L false c) (off : c.enabled = false)
    (awake : c.status ≠ .asleep) (two : ∀ a ∈ L.pairs, 2 ≤ c.consumed (L.incoming a)) : Stage L true c N := by
  cases h with
  | asleep hs _ _ _ _ => contradiction
  | pre hs _ _ start =>
    rw [LConfig.enabled,hs] at off
    cases start with
    | fork _ _ _ ins _ | tau ins _ => simp [Machine,Code.prog,ins] at off
  | par hs g ok cap => exact .par hs g (fun _ r => (stopped hs g (bits small ok) off).2.1 r two) cap
  | exit hs cnt tail => exact .exit hs cnt tail
  | done hs cnt out => exact .done hs cnt out

theorem quiet (h : Stage L true c N) (off : c.enabled = false) :
    (∀ a ∈ L.pairs, Still (L.init (L.outgoing a)) (c.consumed (L.incoming a)) (c.sent (L.outgoing a)) (c.queue (L.incoming a))) ∧
    ((∀ a ∈ L.pairs, 4 ≤ c.consumed (L.incoming a)) → c.status.isDone = true) := by
  cases h with
  | asleep _ no _ _ _ => contradiction
  | pre hs _ _ start =>
    rw [LConfig.enabled,hs] at off
    cases start with
    | fork _ _ _ ins _ | tau ins _ => simp [Machine,Code.prog,ins] at off
  | par hs g ok cap =>
    have out := stopped hs g (fun r _ _ => ok rfl r) off
    exact ⟨out.1,fun complete => (out.2.2 complete).elim⟩
  | exit hs _ last =>
    rw [LConfig.enabled,hs] at off
    cases last with
    | halt => contradiction
    | tau ins _ => simp [Machine,Code.prog,ins] at off
  | done hs cnt _ =>
    refine ⟨?_,by rw [hs]; exact fun _ => rfl⟩; intro a ha
    obtain ⟨_,s,r⟩ := cnt a ha; rw [s,r]; exact full _ _

end EulerianLE.LapScript

namespace EulerianLE.LapScript
open PairFrame ProbeClock BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d} {c : LConfig (Machine code x)}

structure RelaySetup (L : Plan d) (x : ChunkIO d) : Prop where
  same : L.pairs = x.2
  relay : L.relay = true
  init : ∀ j, L.init j = false

private theorem startRelay (setup : RelaySetup L x) :
    Start L (fun _ => 0) (fun _ => 0) (Machine (chunkCode d .relay) x).init (17 * L.pairs.length + 9) := by
  let z : Env d := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
  let b := L.pairs.map relayBranch
  let k : Text d := exitCode L.relay
  let get : Text d := .get fun c => .par (c.store.pi.map relayBranch) k
  refine .tau (z := ⟨z,[.code (.resetCounters get)],none⟩) ?_ (.tau (z := ⟨z,[.code get],none⟩) rfl
    (.tau (z := ⟨z,[.code (.par b k)],none⟩) ?_ (.fork z _ (initial L.pairs) rfl ?_)))
  · unfold get k; rw [setup.relay]; rfl
  · unfold b; rw [setup.same]; rfl
  · intro q; refine ⟨rfl,setup.same.symm,by simp,?_⟩; intro n a ha
    have mem := List.mem_of_getElem? ha
    refine ⟨[.code (relayBranch a)],by simp [ha],rfl,fun _ => le_rfl,17,bare false,?_,by simp [Flags.Holds,bare]⟩
    rw [setup.relay,setup.init]; exact launchRelay (L.diff a mem) (L.sides a mem)

theorem sleep (setup : RelaySetup L x) : Stage L false (LConfig.init (Machine (chunkCode d .relay) x)) 0 :=
  .asleep rfl rfl (fun _ => rfl) (fun _ _ => ⟨rfl,fun _ => le_rfl⟩) (startRelay setup)

structure CheckSetup (L : Plan d) (z : Env d) (j : Fin d) : Prop where
  same : z.store.pi = L.pairs
  role : L.relay = false
  init : ∀ p, L.init p = decide (p = j)
  first : (lexMin z.store.pi).map Prod.snd = some j
  order : ∀ a ∈ L.pairs, a.1 = L.incoming a ∧ a.2 = L.outgoing a
  pair : ∀ a ∈ L.pairs, z.rho a.1 = 2 ∧ z.sig a.1 = 0 ∧ z.rho a.2 = 0 ∧ z.sig a.2 = 2

theorem check {z : Env d} {j : Fin d} (setup : CheckSetup L z j)
    (hs : c.status = .running ⟨z,[.code (globalCheck d)],none⟩) (s : c.sent = z.sig) (r : c.consumed = z.rho) :
    Stage L true c (9 * L.pairs.length + 7) := by
  refine .pre hs ?_ (fun _ => setup.role) ?_
  · intro a ha; obtain ⟨hi,hj⟩ := setup.order a ha; obtain ⟨v,w,_,g⟩ := setup.pair a ha
    rw [s,r,←hi,←hj,w,g,v]; exact ⟨rfl,fun _ => le_rfl⟩
  · rw [s,r]
    let b := L.pairs.map (checkCode j)
    refine .tau (z := ⟨z,[.code (.par b (exitCode L.relay))],none⟩) ?_ (.fork z _ (checkCapacity j L.pairs) rfl ?_)
    · have eq := setup.first; rw [setup.same] at eq
      simp only [RunState.step,bstep,globalCheck,cglB,setup.same,eq,b,checkCode,PairScript.Finish,setup.role,exitCode,checkLast,writeResult,answer]
      rfl
    · intro q; refine ⟨rfl,setup.same,by simp,?_⟩; intro n a ha
      have mem := List.mem_of_getElem? ha
      obtain ⟨hi,hj⟩ := setup.order a mem; obtain ⟨v,w,_,g⟩ := setup.pair a mem
      have ne := L.diff a mem; rw [←hi,←hj] at ne
      refine ⟨[.code (checkCode j a)],by simp [ha],?_,?_,9,bare false,?_,by simp [Flags.Holds,bare]⟩
      · rw [←hi,w]
      · rw [←hi,←hj,g,v]; exact fun _ => le_rfl
      · rw [←hi,←hj,g,v,setup.init,setup.role]; exact launchCheck ne j

end EulerianLE.LapScript

namespace EulerianLE.CircleCut
open LapScript CheckCycles ProbeClock PairFrame TrailTransfer
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}

structure Arrangement (t : ℕ) (ℓ : G.V) (j : Fin (G.deg ℓ)) (c : Env (G.deg ℓ)) (v : G.V) (L : Plan (G.deg v)) : Prop where
  pairs : L.pairs = rep x ℓ c v
  role : L.relay = decide (v ≠ ℓ)
  init : ∀ i, L.init i = decide ((⟨v,i⟩ : G.Port) = ⟨ℓ,j⟩)
  cw : ∀ a ∈ L.pairs, Clockwise ρ t ⟨v,L.outgoing a⟩
  ccw : ∀ a ∈ L.pairs, ¬ Clockwise ρ t ⟨v,L.incoming a⟩
  order : v = ℓ → ∀ a ∈ L.pairs, a.1 = L.incoming a ∧ a.2 = L.outgoing a

variable {j : Fin (G.deg ℓ)}

theorem arrange (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (j : Fin (G.deg ℓ)) (v : G.V) :
    ∃ L, Arrangement ρ t ℓ j c v L := by
  classical
  let M := rep x ℓ c v
  let cw (i : Fin (G.deg v)) := Clockwise ρ t ⟨v,i⟩
  let i (b : Pair (G.deg v)) := if cw b.2 then b.1 else b.2
  let o (b : Pair (G.deg v)) := if cw b.2 then b.2 else b.1
  have hp := pairing ρ h a v
  have color (b) (hb : b ∈ M) : cw b.2 ↔ ¬ cw b.1 := by
    have eq := lookup (hp.nodup_iff.mpr (List.nodup_finRange _)) (p := b.1) (q := b.2) (Or.inl hb)
    have same : partner (rep x ℓ c) ⟨v,b.1⟩ = ⟨v,b.2⟩ := by simp [partner,eq]
    have flip := (ring ρ h a).swap ⟨v,b.1⟩; rw [same] at flip; exact flip
  have dirs (b) (hb : b ∈ M) : cw (o b) ∧ ¬ cw (i b) := by
    have yes := color b hb; unfold i o; split <;> tauto
  let L : Plan (G.deg v) := ⟨M,decide (v ≠ ℓ),i,o,fun k => decide ((⟨v,k⟩ : G.Port) = ⟨ℓ,j⟩),hp,
    fun b _ => by unfold i o; split <;> simp,
    fun b hb e => (dirs b hb).2 (e.symm ▸ (dirs b hb).1)⟩
  refine ⟨L,rfl,rfl,fun _ => rfl,fun b hb => (dirs b hb).1,fun b hb => (dirs b hb).2,?_⟩
  intro ev b hb; subst v
  have mem : b ∈ c.store.pi := by change b ∈ rep x ℓ c ℓ at hb; simpa [rep] using hb
  have yes : cw b.2 := (a.sent _).trans (a.circle.pair b mem).2.2.2
  change b.1 = i b ∧ b.2 = o b; simp [i,o,yes]

variable {v : G.V} {L : Plan (G.deg v)}
theorem mates (e : Arrangement ρ t ℓ j c v L) {b} (hb : b ∈ L.pairs) :
    partner (rep x ℓ c) ⟨v,L.outgoing b⟩ = ⟨v,L.incoming b⟩ := by
  have edge : Edge L.pairs (L.outgoing b) (L.incoming b) := by
    rcases L.sides b hb with s|s
    · right; exact s ▸ hb
    · left; exact s ▸ hb
  have eq := lookup (L.perm.nodup_iff.mpr (List.nodup_finRange _)) edge
  simp [partner,← e.pairs,eq]

theorem findPair (e : Arrangement ρ t ℓ j c v L) (p : Fin (G.deg v)) :
    ∃ b ∈ L.pairs, p = L.incoming b ∨ p = L.outgoing b := by
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp (L.perm.mem_iff.mpr (List.mem_finRange p))
  refine ⟨b,hb,?_⟩; have := L.sides b hb; simp at hp; grind

end EulerianLE.CircleCut

namespace EulerianLE.CircleCut
open LapScript LocalHistory PairEvaluation PairFrame TrailTransfer
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {v : G.V} {L : Plan (G.deg v)}

abbrev node (v : G.V) (u : ℕ) (obs : Fin (G.deg v) → ℕ) :
    LConfig (Machine (chunkCode _ (chunkKind r (ids v))) (x v)) := view (ρ.cfg u) v obs

theorem enabled (v : G.V) (u : ℕ) (obs) : (node ρ v u obs).enabled = (ρ.cfg u).enabled v := by
  cases hs : (ρ.cfg u).status v with
  | asleep | completed => simp [node,Config.enabled,LConfig.enabled,view,hs]
  | running s =>
    change (view (ρ.cfg u) v obs).enabled = _
    cases hi : ((roundAlg G ids r).progs x v).step s <;> simp [Config.enabled,LConfig.enabled,view,hs,hi]

theorem outgoing (e : Arrangement ρ t ℓ j c v L) {p : Fin (G.deg v)} (hp : Clockwise ρ t ⟨v,p⟩) :
    ∃ b ∈ L.pairs, p = L.outgoing b := by
  obtain ⟨b,hb,l|r⟩ := findPair ρ e p
  · subst p; exact (e.ccw b hb hp).elim
  · exact ⟨b,hb,r⟩

theorem used (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (e : Arrangement ρ t ℓ j c v L) (b) (hb : b ∈ L.pairs) :
    C ρ ⟨v,L.incoming b⟩ t = 2 := by
  have s := (painted ρ h a ⟨v,L.incoming b⟩).1
  have no := e.ccw b hb; unfold Clockwise at no; exact (s.resolve_left (fun l => no l.1)).2

theorem inhabited (h : AllRelay ρ ℓ) (e : Arrangement ρ t ℓ j c v L) : ∃ b, b ∈ L.pairs := by
  obtain ⟨p⟩ := port ρ h v; obtain ⟨b,hb,_⟩ := findPair ρ e p; exact ⟨b,hb⟩

private theorem preSafe (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (e : Arrangement ρ t ℓ j c v L)
    {u} (le : u ≤ t) (obs) : Safe L false (node ρ v u obs) := by
  refine ⟨?_,fun _ p => (before ρ h a le ⟨v,p⟩).2⟩
  intro b hb; have zero := (before ρ h a le ⟨v,L.outgoing b⟩).1 (e.cw b hb)
  exact (Nat.eq_zero_of_add_eq_zero_right (show (node ρ v u obs).queue (L.outgoing b) + (node ρ v u obs).consumed (L.outgoing b) = 0 from zero))

private theorem relayStage (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (e : Arrangement ρ t ℓ j c v L) (ne : v ≠ ℓ) :
    ∃ obs N, Stage L false (node ρ v t obs) N := by
  have setup : RelaySetup L (x v) := by
    refine ⟨?_,by simp [e.role,ne],?_⟩
    · rw [e.pairs]; simp [rep,ne,pairsOf]
    · intro i; rw [e.init]; exact decide_eq_false (fun eq => ne (congrArg Sigma.fst eq))
  have kind : chunkKind r (ids v) = .relay := by
    have := h.below v; have eq := h.atRoot; have diff := mt (@h.unique v ℓ) ne
    unfold chunkKind; split_ifs <;> first | rfl | omega
  have reach (u) (le : u ≤ t) : ∃ obs N, Stage L false (node ρ v u obs) N := by
    induction u with
    | zero =>
      refine ⟨0,0,?_⟩
      have init : node ρ v 0 0 = LConfig.init (Machine (chunkCode _ (chunkKind r (ids v))) (x v)) := (execution ρ h.fair v).init
      rw [init,kind]; exact sleep setup
    | succ u ih =>
      obtain ⟨obs,N,st⟩ := ih (by omega)
      obtain ⟨b,eq|op⟩ := (execution ρ h.fair v).next u obs
      · change node ρ v (u+1) b = node ρ v u obs at eq; exact ⟨b,N,by rw [eq]; exact st⟩
      · exact ⟨b,stable st (preSafe ρ h a e (by omega) obs) op⟩
  exact reach t le_rfl

theorem atBoundary (h : AllRelay ρ ℓ) (a : Ready ρ ℓ t m c) (e : Arrangement ρ t ℓ j c v L)
    (pick : (lexMin c.store.pi).map Prod.snd = some j) : ∃ obs N, Stage L true (node ρ v t obs) N := by
  by_cases ne : v = ℓ
  · subst v
    have setup : CheckSetup L c j := by
      have same : L.pairs = c.store.pi := by rw [e.pairs]; simp [rep]
      refine ⟨same.symm,by simp [e.role],fun p => by simp [e.init],pick,e.order rfl,?_⟩
      rw [same]; exact a.circle.pair
    exact ⟨0,_,LapScript.check setup a.status (funext a.sent) (funext a.used)⟩
  obtain ⟨obs,N,st⟩ := relayStage ρ h a e ne
  have on : (ρ.cfg t).enabled ℓ = true := by rw [Config.enabled,a.status]; rfl
  have off : (node ρ v t obs).enabled = false := by
    rw [enabled]; exact Bool.eq_false_iff.mpr fun act => ne (SchedulerGate.uniqueEnabled ρ t v ℓ act on)
  have awake : (node ρ v t obs).status ≠ .asleep := by
    intro asleep; obtain ⟨b,hb⟩ := inhabited ρ h e
    have two : (node ρ v t obs).consumed (L.incoming b) = 2 := used ρ h a e b hb
    cases st with
    | asleep _ _ zero _ _ => rw [zero] at two; contradiction
    | pre hs _ _ _ | par hs _ _ _ | exit hs _ _ | done hs _ _ => rw [hs] at asleep; contradiction
  exact ⟨obs,N,initialOff st (preSafe ρ h a e le_rfl obs) off awake (fun b hb => (used ρ h a e b hb).ge)⟩

end EulerianLE.CircleCut

namespace EulerianLE.CircleCut
open LapScript LocalHistory PairEvaluation PairFrame TrailTransfer
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {L : ∀ v, Plan (G.deg v)}

structure Setup (ℓ : G.V) (t : ℕ) (m : Fin (G.deg ℓ) → Fin (G.deg ℓ)) (c : Env (G.deg ℓ))
    (j : Fin (G.deg ℓ)) (L : ∀ v, Plan (G.deg v)) : Prop where
  hyp : AllRelay ρ ℓ
  cut : Ready ρ ℓ t m c
  root : Clockwise ρ t ⟨ℓ,j⟩
  pick : (lexMin c.store.pi).map Prod.snd = some j
  plan : ∀ v, Arrangement ρ t ℓ j c v (L v)

def Active (L : ∀ v, Plan (G.deg v)) (u : ℕ) := ∀ v, ∃ obs N, Stage (L v) true (node ρ v u obs) N

variable (h : Setup ρ ℓ t m c j L)
include h

theorem safe {u} (act : Active ρ L u) (v obs) : Safe (L v) true (node ρ v u obs) := by
  refine ⟨?_,by simp⟩; intro b hb
  let p : G.Port := ⟨v,(L v).outgoing b⟩
  have rev : ¬ Clockwise ρ t (G.link p) := by
    rw [(ring ρ h.hyp h.cut).flip]; exact not_not.mpr ((h.plan v).cw b hb)
  have none (z : G.Port) (hz : ¬ Clockwise ρ t z) : S ρ z u = 0 := by
    obtain ⟨w,i⟩ := z; obtain ⟨a,ha,rfl|rfl⟩ := findPair ρ (h.plan w) i
    · obtain ⟨_,_,stage⟩ := act w; exact (debt stage a ha).1
    · exact (hz ((h.plan w).cw a ha)).elim
  have wire := TrailWire.wire ρ p u
  have eq := none _ rev; unfold S at eq; unfold Config.delivered at wire
  change ((ρ.cfg u).queue p).length = 0; omega

theorem active {u} (le : t ≤ u) : Active ρ L u := by
  induction u,le using Nat.le_induction with
  | base => exact fun v => atBoundary ρ h.hyp h.cut (h.plan v) h.pick
  | succ u le ih =>
    intro v; obtain ⟨obs,N,st⟩ := ih v
    obtain ⟨b,eq|op⟩ := (execution ρ h.hyp.fair v).next u obs
    · change node ρ v (u+1) b = node ρ v u obs at eq; exact ⟨b,N,by rw [eq]; exact st⟩
    · exact ⟨b,stable st (safe ρ h ih v obs) op⟩

theorem drain (u) (le : t ≤ u) (v : G.V) : ∃ w, u ≤ w ∧ (ρ.cfg w).enabled v = false := by
  obtain ⟨obs,N,st⟩ := active ρ h le v
  induction N using Nat.strong_induction_on generalizing u obs with
  | h N ih =>
    cases on : (ρ.cfg u).enabled v with
    | false => exact ⟨u,le_rfl,on⟩
    | true =>
      obtain ⟨b,op⟩ := (execution ρ h.hyp.fair v).go u obs ((enabled ρ v u obs).trans on)
      obtain ⟨⟨M,lt,next⟩,_⟩ := LapScript.step st (safe ρ h (active ρ h le) v obs) op
      obtain ⟨w,uw,off⟩ := ih M lt (u+1) (by omega) b next
      exact ⟨w,by omega,off⟩

theorem atCut (v : G.V) : ((ρ.cfg t).status v).isDone = false := by
  obtain ⟨obs,N,st⟩ := active ρ h le_rfl v
  change (node ρ v t obs).status.isDone = false
  cases st with
  | done _ cnt _ =>
    obtain ⟨a,ha⟩ := inhabited ρ h.hyp (h.plan v)
    have s : S ρ ⟨v,(L v).outgoing a⟩ t = 4 := (cnt a ha).2.1
    have two : S ρ ⟨v,(L v).outgoing a⟩ t = 2 := (h.plan v).cw a ha
    omega
  | asleep eq _ _ _ _ | pre eq _ _ _ | par eq _ _ _ | exit eq _ _ => rw [eq]; rfl

omit h in
theorem persists {v : G.V} {u w} (le : u ≤ w) (done : ((ρ.cfg u).status v).isDone = true) :
    ((ρ.cfg w).status v).isDone = true := by
  induction w,le using Nat.le_induction with
  | base => exact done
  | succ w _ ih =>
    have next := ρ.next w
    cases he : ρ.ev w with
    | none => rw [he] at next; rw [next.1]; exact ih
    | some ev =>
      rw [he] at next
      cases hv : (ρ.cfg w).status v with
      | asleep | running => rw [hv] at ih; contradiction
      | completed y =>
        by_cases eq : v = LocalHistory.site ev
        · subst v; cases ev with
          | wake v | op v => change (ρ.cfg w).status v = _ at hv; simp [Config.step,hv] at next
          | deliver p =>
            simp only [Config.step] at next; repeat' split at next
            all_goals first | contradiction | (rw [←Option.some.inj next]; exact ih)
        · have fixed := congrArg LConfig.status (LocalHistory.away ev next v eq 0)
          exact (congrArg Status.isDone fixed).trans ih

theorem event (v : G.V) {u} (done : ρ.CompletesAt v u) :
    t ≤ u ∧ (ρ.cfg u).enabled v = true ∧ ∃ obs, Witness (L v) (node ρ v u obs) := by
  have le : t ≤ u := by
    by_contra! lt; have e := persists ρ lt done.2; rw [atCut ρ h v] at e; contradiction
  obtain ⟨obs,N,st⟩ := active ρ h le v
  have diff : (node ρ v u obs).status.isDone = false := done.1
  obtain ⟨b,next⟩ := (execution ρ h.hyp.fair v).next u obs
  have eq : (node ρ v (u+1) b).status.isDone = true := done.2
  have op : (node ρ v u obs).opStep = some (node ρ v (u+1) b) := by
    change node ρ v (u+1) b = node ρ v u obs ∨ LStep _ (node ρ v u obs) (node ρ v (u+1) b) at next
    generalize node ρ v u obs = q at diff next ⊢
    generalize node ρ v (u+1) b = z at eq next ⊢
    rcases next with rfl|step
    · exact (Bool.false_ne_true (diff.symm.trans eq)).elim
    cases step with
    | deliver => exact (Bool.false_ne_true (diff.symm.trans eq)).elim
    | wake => contradiction
    | op _ e => exact e
  refine ⟨le,?_,obs,(LapScript.step st (safe ρ h (active ρ h le) v obs) op).2 eq⟩
  rw [← enabled ρ v u obs]
  generalize node ρ v u obs = q at op ⊢
  cases hs : q.status with
  | asleep | completed => simp [LConfig.opStep,hs] at op
  | running st =>
    rw [LConfig.enabled,hs]; simp only [LConfig.opStep,hs] at op
    repeat' split at op
    all_goals first | contradiction | simp_all only [Option.isSome_some,Bool.true_or,Bool.or_true] | rfl

end EulerianLE.CircleCut

namespace EulerianLE.CircleCut
open LapScript LocalHistory PairEvaluation PairFrame TrailTransfer DoubleLap
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {L : ∀ v, Plan (G.deg v)} (h : Setup ρ ℓ t m c j L)
include h

theorem engine : Engine ρ t (rep x ℓ c) (Clockwise ρ t) ⟨ℓ,j⟩ := by
  have still (v : G.V) (u) (le : t ≤ u) (off : (ρ.cfg u).enabled v = false) (b) (hb : b ∈ (L v).pairs) :
      Still ((L v).init ((L v).outgoing b)) (C ρ ⟨v,(L v).incoming b⟩ u)
        (S ρ ⟨v,(L v).outgoing b⟩ u) (((ρ.cfg u).queue ⟨v,(L v).incoming b⟩).length) := by
    obtain ⟨obs,_,st⟩ := active ρ h le v
    exact (quiet st ((enabled ρ v u obs).trans off)).1 b hb
  refine ⟨ring ρ h.hyp h.cut,h.root,le_of_eq (Eq.symm h.root),drain ρ h,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨v,p⟩ hp u le off
    obtain ⟨b,hb,rfl⟩ := outgoing ρ (h.plan v) hp
    rw [mates ρ (h.plan v) hb]; exact (still v u le off b hb).follow
  · intro u le off
    obtain ⟨b,hb,eq⟩ := outgoing ρ (h.plan ℓ) h.root
    rw [eq,mates ρ (h.plan ℓ) hb]
    exact (still ℓ u le off b hb).advance (by rw [(h.plan ℓ).init]; simp [eq])
  · rintro ⟨v,p⟩ hp ne u le
    obtain ⟨b,hb,rfl⟩ := outgoing ρ (h.plan v) hp
    obtain ⟨_,_,st⟩ := active ρ h le v
    rw [mates ρ (h.plan v) hb]; exact (debt st b hb).2 (by rw [(h.plan v).init]; exact decide_eq_false ne)
  · intro v u le off all
    obtain ⟨obs,_,st⟩ := active ρ h le v
    apply (quiet st ((enabled ρ v u obs).trans off)).2
    intro b hb; have val := all _ ((h.plan v).cw b hb); rw [mates ρ (h.plan v) hb] at val; exact val
  · rintro ⟨v,p⟩ hp u le off
    obtain ⟨b,hb,rfl⟩ := outgoing ρ (h.plan v) hp
    rw [mates ρ (h.plan v) hb]; exact (still v u le off b hb).four
  · intro u done
    obtain ⟨le,on,obs,st,_,_,cnt⟩ := event ρ h ℓ done
    obtain ⟨b,hb,eq⟩ := outgoing ρ (h.plan ℓ) h.root
    refine ⟨le,on,?_⟩
    rw [eq,mates ρ (h.plan ℓ) hb]; exact (cnt b hb).2.2.ge

private theorem finished (v : G.V) : ∃ y, ρ.CompletesWith v y ∧ y.1 = answer (L v).relay ∧
    ∃ u st, roundStoreAt ρ v u = some st ∧ ∀ i, st.qout i = some .zero := by
  obtain ⟨k,le,done⟩ := completes ρ h.hyp.fair (engine ρ h) v
  obtain ⟨obs,N,st⟩ := active ρ h le v
  have result : ∃ y, (ρ.cfg k).status v = .completed y ∧ y.1 = answer (L v).relay := by
    change (node ρ v k obs).status.isDone = true at done
    cases st with
    | done eq _ res => exact ⟨_,eq,res⟩
    | asleep eq _ _ _ _ | pre eq _ _ _ | par eq _ _ _ | exit eq _ _ => rw [eq] at done; contradiction
  obtain ⟨y,output,res⟩ := result
  have ex : ∃ u, ((ρ.cfg u).status v).isDone = true := ⟨k,done⟩
  have reach := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero => rw [e,ρ.start] at reach; contradiction
  | succ u =>
    have last : ρ.CompletesAt v u := by
      have no := Nat.find_min ex (show u < Nat.find ex by omega)
      exact ⟨Bool.eq_false_iff.mpr no,by rwa [← e]⟩
    obtain ⟨_,_,ob,w,run,sign,_⟩ := event ρ h v last
    change (ρ.cfg u).status v = .running w at run
    refine ⟨y,⟨k,output⟩,res,u,(w : State _).ctx.store,by simp [roundStoreAt,run],?_⟩
    intro i; obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp ((L v).perm.mem_iff.mpr (List.mem_finRange i))
    simp at mem; rcases mem with rfl|rfl; exact (sign.2 a ha).1; exact (sign.2 a ha).2

theorem election : ∃ y, ρ.Outputs y ∧ SuccessfulWith G y ℓ ∧
    (∀ w, w ≠ ℓ → ∀ tw tℓ, ρ.CompletesAt w tw → ρ.CompletesAt ℓ tℓ → tw < tℓ) ∧
    ∀ v, ∃ u st, roundStoreAt ρ v u = some st ∧ ∀ i, st.qout i = some .zero := by
  choose y out res wrote using finished ρ h
  refine ⟨y,out,⟨?_,?_⟩,?_,wrote⟩
  · rw [res,(h.plan ℓ).role]; simp [answer]
  · intro v ne; rw [res,(h.plan v).role]; simp [ne,answer]
  · intro w ne tw tl dw dl
    have early := earlier ρ (engine ρ h) w ne tl dl
    by_contra! lt
    have now := persists ρ lt early; rw [dw.1] at now; contradiction

end EulerianLE.CircleCut

namespace EulerianLE.CircleCut

theorem finish (G : Network) (hG : G.IsEulerian) (ids : G.V → ℕ) (hid : Function.Injective ids)
    (r : ℕ) (hr : 1 ≤ r) (x : ∀ u, CIO G u) (hx : ValidConfig G ids r x)
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (hρ : IsFair ρ)
    (ℓ : G.V) (hℓ : IsLocalLeader ids r (pairsOf G x) ℓ) (hnc : ∀ u, ids u < r) :
    ∃ y, ρ.Outputs y ∧ SuccessfulWith G y ℓ ∧
      (∀ w, w ≠ ℓ → ∀ tw tℓ, ρ.CompletesAt w tw → ρ.CompletesAt ℓ tℓ → tw < tℓ) ∧
      (∀ i : Fin (G.deg ℓ), ∃ t st, roundStoreAt ρ ℓ t = some st ∧ st.qout i = some .zero) ∧
      (∀ i : Fin (G.deg ℓ), ∀ y ∈ (relayTrail ids r (pairsOf G x) ⟨ℓ, i⟩).1,
        ∃ t st, roundStoreAt ρ y.1 t = some st ∧ st.qout y.2 = some .zero) := by
  have h : AllRelay ρ ℓ := ⟨hG,hid,hr,hx,hρ,hℓ.1,hnc⟩
  obtain ⟨t,m,c,a⟩ := boundary ρ h
  obtain ⟨j,root,pick⟩ := launch ρ h a
  choose L layout using arrange ρ h a j
  have setup : Setup ρ ℓ t m c j L := ⟨h,a,root,pick,layout⟩
  obtain ⟨y,out,win,last,wrote⟩ := election ρ setup
  refine ⟨y,out,win,last,?_,?_⟩
  · intro i; obtain ⟨u,s,run,zero⟩ := wrote ℓ; exact ⟨u,s,run,zero i⟩
  · intro i p _; obtain ⟨u,s,run,zero⟩ := wrote p.1; exact ⟨u,s,run,zero p.2⟩

end EulerianLE.CircleCut

namespace EulerianLE.MixedZone
open ProbeClock PairFrame ProbeMap PairEvaluation ProbeSignal LocalHistory TrailTransfer RelayCover CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}

structure Mixed (ℓ : G.V) : Prop where
  graph : G.IsEulerian
  unique : Function.Injective ids
  pos : 1 ≤ r
  valid : ValidConfig G ids r x
  fair : IsFair ρ
  localLeader : IsLocalLeader ids r (pairsOf G x) ℓ
  counting : ∃ u, r ≤ ids u

variable (h : Mixed ρ ℓ)

def Core (ids : G.V → ℕ) (r : ℕ) (x : ∀ v, CIO G v) (ℓ : G.V) (p : G.Port) :=
  p.1 = ℓ ∨ ∃ i : Fin (G.deg ℓ), Inside (pairsOf G x) (relayTrail ids r (pairsOf G x) ⟨ℓ,i⟩).1 p

private theorem interior {pp : ∀ v, Pairs (G.deg v)} {nr : G.V → Bool} {p q : G.Port} {ys}
    (path : Route pp nr p q ys) {z} (inside : Inside pp ys z) : nr z.1 = false := by
  obtain ⟨y,hy,e⟩ := inside
  have low : nr y.1 = false := by
    clear e; induction path with
    | edge => contradiction
    | relay _ low _ ih => rcases List.mem_cons.mp hy with rfl|mem; exact low; exact ih mem
  rcases e with rfl|rfl; exact low; unfold partner; split <;> exact low

include h

theorem fixed {m} (d : Describes ids r (pairsOf G x) ℓ m) (i) : m i ≠ i := by
  intro eq; obtain ⟨q,hit,le⟩ := (d.fixed i).mp eq
  obtain ⟨z,e,f⟩ := h.localLeader.2 i; rw [hit] at e; cases e; rw [f] at le
  have := h.localLeader.1; omega

theorem cutExists : ∃ t m c, Ready ρ ℓ t m c := by
  have hl := h.localLeader.1
  obtain ⟨m,desc⟩ := existsMap (pp := pairsOf G x) h.valid.1 h.unique hl
  have kind : (roundAlg G ids r).progs x ℓ = Prog (x ℓ) := by
    change chunkProg _ (chunkKind r (ids ℓ)) _ = chunkProg _ .check _
    have hr := h.pos; unfold chunkKind; split_ifs <;> first | rfl | omega
  obtain ⟨t,c,st,hs,eq,ok,res,s,u⟩ := CircleCut.cutAux kind (execution ρ h.fair ℓ) (fun _ _ => rfl)
    (signals ρ h.graph h.unique h.pos h.valid h.fair hl desc) desc.inv (fixed ρ h desc) (h.valid.1 ℓ)
  have e : (st : RunState (G.deg ℓ) (Store (G.deg ℓ))) = ⟨c,[.code (globalCheck _)],none⟩ := eq_of_heq eq
  subst st; exact ⟨t,m,c,desc,ok,res,hs,congrFun s,congrFun u⟩

theorem host {p : G.Port} (core : Core ids r x ℓ p) (nr : NonRelay G ids r p.1) : p.1 = ℓ := by
  rcases core with eq|⟨i,inside⟩; exact eq
  obtain ⟨q,e,_⟩ := h.localLeader.2 i
  let pp := pairsOf G x
  have path : Route pp (fun v => decide (NonRelay G ids r v)) ⟨ℓ,i⟩ q (relayTrail ids r pp ⟨ℓ,i⟩).1 :=
    route (Prod.ext rfl e : relayTrail ids r pp ⟨ℓ,i⟩ = ((relayTrail ids r pp ⟨ℓ,i⟩).1,some q))
  have := interior path inside; simp [nr] at this

theorem noCount {p : G.Port} (core : Core ids r x ℓ p) : ids p.1 < r := by
  by_contra! le; have e := host ρ h core (le.trans (Nat.le_succ _))
  rw [e] at le; have := h.localLeader.1; omega

theorem cross {p} (core : Core ids r x ℓ p) : Core ids r x ℓ (G.link p) := by
  let pp := pairsOf G x
  obtain ⟨i,src⟩ : ∃ i : Fin (G.deg ℓ), p = ⟨ℓ,i⟩ ∨ Inside pp (relayTrail ids r pp ⟨ℓ,i⟩).1 p := by
    rcases core with e|⟨i,intr⟩
    · obtain ⟨v,i⟩ := p; change v = ℓ at e; subst v; exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr intr⟩
  obtain ⟨q,e,last⟩ := h.localLeader.2 i
  have path : Route pp (fun v => decide (NonRelay G ids r v)) ⟨ℓ,i⟩ q (relayTrail ids r pp ⟨ℓ,i⟩).1 :=
    route (Prod.ext rfl e : relayTrail ids r pp ⟨ℓ,i⟩ = ((relayTrail ids r pp ⟨ℓ,i⟩).1,some q))
  have step : G.link p = ⟨ℓ,i⟩ ∨ G.link p = q ∨ Inside pp (relayTrail ids r pp ⟨ℓ,i⟩).1 (G.link p) := by
    rcases src with rfl|s; exact Or.inr (across path).1; exact (across path).2 p s
  rcases step with e|e|inside
  · left; rw [e]
  · left; rw [e]; exact last
  · exact Or.inr ⟨i,inside⟩

theorem paired {p} (core : Core ids r x ℓ p) : Core ids r x ℓ (partner (pairsOf G x) p) := by
  rcases core with eq|⟨i,z,hz,eq⟩
  · left; unfold partner; split <;> exact eq
  · refine Or.inr ⟨i,z,hz,?_⟩; rcases eq with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl (TrailMate.mate (pp := pairsOf G x) h.valid.1 _).2

theorem shared : ∃ v : G.V, (∃ i, Core ids r x ℓ ⟨v,i⟩) ∧ (∃ j, ¬ Core ids r x ℓ ⟨v,j⟩) := by
  by_contra! same
  obtain ⟨v,hv⟩ := h.counting
  have full (w) (path : Relation.ReflTransGen G.Adjacent ℓ w) : ∀ i, Core ids r x ℓ ⟨w,i⟩ := by
    induction path with
    | refl => exact fun _ => Or.inl rfl
    | tail _ edge ih =>
      obtain ⟨⟨u,i⟩,rfl,rfl⟩ := edge
      exact same _ ⟨_,cross ρ h (ih i)⟩
  obtain ⟨⟨u,i⟩⟩ := h.graph.2.1
  have port : Nonempty (Fin (G.deg v)) := by
    cases h.graph.2.2 u v with
    | refl => exact ⟨i⟩
    | tail _ e => obtain ⟨p,_,rfl⟩ := e; exact ⟨(G.link p).2⟩
  obtain ⟨i⟩ := port
  exact (noCount ρ h (full v (h.graph.2.2 _ _) i)).not_ge hv

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open ProbeClock PairFrame ProbeMap PairEvaluation ProbeSignal LocalHistory TrailTransfer RelayCover CircleCut CheckCycles GammaLift
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ u, CIO G u}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}

theorem away (h : Mixed ρ ℓ) (c : Env (G.deg ℓ)) : Away ids r (pairsOf G x) (rep x ℓ c) := by
  intro v ne; exact Function.update_of_ne (show v ≠ ℓ by rintro rfl; exact ne h.localLeader.1) _ _

theorem pairing (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (v) : IsPairing (rep x ℓ c v) := by
  by_cases e : v = ℓ
  · subst v; simpa [rep] using a.circle.matching
  · simpa [rep,e,pairsOf] using h.valid.1 v

private theorem rootConnected (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (i j : Fin (G.deg ℓ)) :
    SameCircuit (rep x ℓ c) ⟨ℓ,i⟩ ⟨ℓ,j⟩ := by
  have arc (i j : Fin (G.deg ℓ)) (mem : (i,j) ∈ c.store.W) := trail (away ρ h c) ((a.desc.edge i j).mpr (a.circle.arc i j mem))
  have conn := a.circle.path i j
  induction conn with
  | refl => exact .refl _
  | matchEdge e =>
    have eq := lookup (a.circle.matching.nodup_iff.mpr (List.nodup_finRange _)) e
    exact .rel _ _ (Or.inr (by simp [partner,rep,eq]))
  | arc e => rcases e with l|l; exact arc _ _ l; exact .symm _ _ (arc _ _ l)
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ l r => exact .trans _ _ _ l r

private theorem paintTrail (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (i : Fin (G.deg ℓ)) :
    let p : G.Port := ⟨ℓ,i⟩
    let pp := pairsOf G x
    S ρ (G.link p) t = C ρ p t ∧ ∀ y ∈ (relayTrail ids r pp p).1,
      C ρ y t = S ρ p t ∧ S ρ (partner pp y) t = S ρ p t ∧ C ρ (partner pp y) t = C ρ p t ∧
      S ρ y t = C ρ p t ∧ S ρ (G.link y) t = C ρ y t ∧ S ρ (G.link (partner pp y)) t = C ρ (partner pp y) t := by
  let p : G.Port := ⟨ℓ,i⟩; let q : G.Port := ⟨ℓ,m i⟩; let pp := pairsOf G x
  have diff : i ≠ m i := by
    exact Ne.symm (fixed ρ h a.desc i)
  have hit : succPort ids r pp p = some q := (a.desc.edge _ _).mpr ⟨rfl,diff⟩
  have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
    route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
  have lim (i) : S ρ ⟨ℓ,i⟩ t ≤ 2 := by rw [a.sent]; rcases (a.circle.ends i).2.2 with v|v <;> omega
  have fwd := ((PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q h.localLeader.1.ge hit).1 t (lim i) (lim (m i))).1
  obtain ⟨s,r',_⟩ := a.circle.ends i
  have there : C ρ q t = S ρ p t := (a.used _).trans (r'.trans (a.sent _).symm)
  have back : C ρ p t = S ρ q t := (a.used _).trans (s.symm.trans (a.sent _).symm)
  obtain ⟨front,_,interior⟩ := FullTrail.tight ρ path t fwd there back
  exact ⟨front,by rw [← back] at interior; exact interior⟩

theorem painted (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (z : G.Port) (core : Core ids r x ℓ z) : Painted ρ (rep x ℓ c) t z := by
  let pp := pairsOf G x
  have src (i) : Split ρ t ⟨ℓ,i⟩ := by unfold Split; rw [a.sent,a.used]; exact (a.circle.ends i).2.2
  have changePair (v : G.Port) (ne : v.1 ≠ ℓ) : partner (rep x ℓ c) v = partner pp v := by
    unfold partner rep; rw [Function.update_of_ne ne]
  by_cases root : z.1 = ℓ
  · obtain ⟨v,i⟩ := z; change v = ℓ at root; subst v
    refine ⟨src i,(paintTrail ρ h a i).1,?_⟩
    obtain ⟨j,e⟩ := GammaCut.touches (M := c.store.pi) (a.circle.matching.mem_iff.mpr (List.mem_finRange i))
    have hit := lookup (a.circle.matching.nodup_iff.mpr (List.nodup_finRange _)) e
    have eq : partner (rep x ℓ c) ⟨ℓ,i⟩ = ⟨ℓ,j⟩ := by simp [partner,rep,hit]
    rw [eq,a.sent,a.used]
    rcases e with fj|bj
    · obtain ⟨l,_,_,s⟩ := a.circle.pair _ fj; exact s.trans l.symm
    · obtain ⟨_,s,r',_⟩ := a.circle.pair _ bj; exact s.trans r'.symm
  obtain ⟨i,y,hy,e⟩ := core.resolve_left root
  have color := src i
  obtain ⟨cy,sw,cw,sy,wy,ww⟩ := (paintTrail ρ h a i).2 y hy
  unfold Painted; rw [changePair z root]
  rcases e with rfl|rfl
  · refine ⟨?_,wy,sw.trans cy.symm⟩; unfold Split at color ⊢; rw [sy,cy]; exact color.symm.imp And.symm And.symm
  · refine ⟨?_,ww,?_⟩
    · unfold Split at color ⊢; rw [sw,cw]; exact color
    · rw [(TrailMate.mate (pp := pp) h.valid.1 y).2]; exact sy.trans cw.symm

theorem port (h : Mixed ρ ℓ) (v : G.V) : Nonempty (Fin (G.deg v)) := by
  obtain ⟨⟨u,i⟩⟩ := h.graph.2.1
  have path := h.graph.2.2 u v
  cases path with
  | refl => exact ⟨i⟩
  | tail _ e => obtain ⟨p,_,rfl⟩ := e; exact ⟨(G.link p).2⟩

theorem launch (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) :
    ∃ j : Fin (G.deg ℓ), Clockwise ρ t ⟨ℓ,j⟩ ∧ (lexMin c.store.pi).map Prod.snd = some j := by
  have ne : c.store.pi ≠ [] := by
    intro e; obtain ⟨i⟩ := port ρ h ℓ
    have mem := a.circle.matching.mem_iff.mpr (List.mem_finRange i); simp [e] at mem
  obtain ⟨b,hb,pick⟩ := CircleCut.lex ne
  refine ⟨b.2,(a.sent b.2).trans (a.circle.pair b hb).2.2.2,?_⟩
  rw [pick]; rfl

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open PairEvaluation LocalHistory TrailTransfer RelayCover
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}

/-- The reverse flow is never greater at the upstream endpoint than it
was at any previous cut, even while the flows are in flight. -/
private theorem downstream {pp : ∀ v, Pairs (G.deg v)} {nr : G.V → Bool} {p q : G.Port} {ys}
    (path : Route pp nr p q ys) (t : ℕ) (fw : ForwardsAway ρ pp ys t) :
    ∀ y ∈ ys, C ρ p t ≤ S ρ y t ∧ C ρ q t ≤ S ρ (partner pp y) t := by
  have wire (p) : C ρ p t ≤ S ρ (G.link p) t := by
    have := PulseAccounting.ledger ρ t p; unfold C S; omega
  induction path with
  | edge => simp
  | @relay p q y ys eq _ path ih =>
    have later : ForwardsAway ρ pp ys t := fun z hz => fw z (List.mem_cons_of_mem _ hz)
    have lo : C ρ p t ≤ S ρ y t := by rw [←eq]; exact wire p
    have hi := (wire q).trans (cut ρ path t later).1
    intro z hz; rcases List.mem_cons.mp hz with rfl|mem
    · exact ⟨lo,hi⟩
    · obtain ⟨l,r⟩ := ih later z mem; exact ⟨lo.trans ((fw y List.mem_cons_self).2.trans l),r⟩

variable (h : Mixed ρ ℓ)
include h

private theorem counting (u : G.V) (hu : r ≤ ids u) :
    CounterResponse.Profile (fun t a => view (ρ.cfg t) u a) ∧ CounterResponse.Extra (x u) (fun t a => view (ρ.cfg t) u a) := by
  have kind : (roundAlg G ids r).progs x u = chunkProg (G.deg u) .counting (x u) := by
    change chunkProg _ (chunkKind r (ids u)) _ = _
    simp [chunkKind,hu,show r ≠ 0 from Nat.ne_of_gt h.pos]
  exact ⟨CounterResponse.profile (x := x u) (execution ρ h.fair u) kind,
    CounterResponse.extra (execution ρ h.fair u) (fun _ _ => rfl) kind⟩

theorem other {p : G.Port} (hp : r ≤ ids p.1) : ∃ q, succPort ids r (pairsOf G x) p = some q ∧ r ≤ ids q.1 := by
  obtain ⟨⟨v,i⟩,hit,nr,_,back⟩ := TrailMate.successor (pp := pairsOf G x) h.valid.1 p (show NonRelay G ids r p.1 from hp.trans (Nat.le_succ _))
  refine ⟨_,hit,?_⟩; change r ≤ ids v
  by_contra! lt; change r ≤ ids v + 1 at nr
  have hl := h.localLeader.1
  have eq : v = ℓ := h.unique (by omega); subst v
  obtain ⟨z,e,u⟩ := h.localLeader.2 i; rw [back] at e; cases e; rw [u] at hp; omega

theorem cap (p : G.Port) (hp : r ≤ ids p.1) (t) : S ρ p t ≤ 2 ∧ (S ρ p t = 2 → 0 < C ρ p t) :=
  (counting ρ h p.1 hp).1.bounded t p.2

theorem sent (p : G.Port) (hp : r ≤ ids p.1) : ∃ t, ∀ u, t ≤ u → S ρ p u = 2 := by
  obtain ⟨q,hit,hq⟩ := other ρ h hp
  have edge := (PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q (hp.trans (Nat.le_succ _)) hit).2.1
    (fun t => ⟨(cap ρ h p hp t).1,(cap ρ h q hq t).1⟩)
  obtain ⟨t,first⟩ := (counting ρ h q.1 hq).2.first
  obtain ⟨u,arr⟩ := edge.2.1 t
  have positive := (first q.2).trans_le arr
  obtain ⟨s,le,ans⟩ := (counting ρ h p.1 hp).1.answers u
  have yes : S ρ p s = 2 := ans p.2 (positive.trans_le (TrailWire.mono ρ _ le))
  exact ⟨s,fun u su => le_antisymm (cap ρ h p hp u).1 (yes.ge.trans (QuietExit.sentMono ρ su p))⟩

theorem countDone (v : G.V) (hv : r ≤ ids v) : ρ.CompletesWith v (x v) := by
  have delivery (i : Fin (G.deg v)) : ∃ t, ∀ u, t ≤ u → 2 ≤ (ρ.cfg u).delivered ⟨v,i⟩ := by
    let p : G.Port := ⟨v,i⟩
    obtain ⟨q,hit,hq⟩ := other ρ h (p := p) hv
    have edge := (PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q (hv.trans (Nat.le_succ _)) hit).2.1
      (fun t => ⟨(cap ρ h p hv t).1,(cap ρ h q hq t).1⟩)
    obtain ⟨t,full⟩ := sent ρ h q hq; obtain ⟨w,hw⟩ := edge.2.1 t
    exact ⟨w,fun u le => (full t le_rfl).ge.trans (hw.trans (TrailWire.mono ρ _ le))⟩
  choose f hf using delivery
  obtain ⟨t,_,done⟩ := (counting ρ h v hv).2.returns ⟨Finset.univ.sup f,fun u le i => hf i u ((Finset.le_sup (f := f) (Finset.mem_univ i)).trans le)⟩
  exact ⟨t,done⟩

/-- A second pulse at one side of an exterior relay presupposes a
completed forward in the other direction. In particular, its first two
forwards cannot both start from the same side. -/
theorem split (z : G.Port) (out : ¬ Core ids r x ℓ z) (relay : ¬ NonRelay G ids r z.1) :
    (∀ t, D ρ z t ≤ 2 ∧ (2 ≤ D ρ z t → 0 < S ρ z t)) ∧
    ∃ t, ∀ u, t ≤ u → C ρ z u = 2 ∧ S ρ z u = 2 := by
  let pp := pairsOf G x
  obtain ⟨⟨v,i⟩,nr,y,hy,side⟩ := (cover h.valid z).resolve_left relay
  have hv : r ≤ ids v := by
    change r ≤ ids v + 1 at nr; by_contra! lt
    have hl := h.localLeader.1; have e : v = ℓ := h.unique (by omega); subst v
    exact out (Or.inr ⟨i,y,hy,side⟩)
  let p : G.Port := ⟨v,i⟩
  obtain ⟨q,hit,hq⟩ := other ρ h (p := p) hv
  have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
    route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
  have caps t := And.intro (cap ρ h p hv t).1 (cap ρ h q hq t).1
  have law := PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q nr hit
  obtain ⟨a,pa⟩ := sent ρ h p hv; obtain ⟨b,qb⟩ := sent ρ h q hq
  obtain ⟨⟨k,stable⟩,_⟩ := law.2.2 caps ⟨max a b,pa _ (le_max_left _ _),qb _ (le_max_right _ _)⟩ y hy
  constructor
  · intro t
    have fw := (law.1 t (caps t).1 (caps t).2).1
    obtain ⟨up,dn⟩ := (cut ρ path t fw).2.2 y hy
    obtain ⟨lo,hi⟩ := downstream ρ path t fw y hy
    have wire : D ρ z t ≤ S ρ (G.link z) t := by have := TrailWire.wire ρ z t; unfold D S; omega
    rcases side with rfl|rfl
    · have bnd := wire.trans up; have top := cap ρ h p hv t
      exact ⟨bnd.trans top.1,fun two => (top.2 (le_antisymm top.1 (two.trans bnd))).trans_le lo⟩
    · have bnd := wire.trans dn; have top := cap ρ h q hq t
      exact ⟨bnd.trans top.1,fun two => (top.2 (le_antisymm top.1 (two.trans bnd))).trans_le hi⟩
  · refine ⟨k,fun u le => ?_⟩; obtain ⟨a,b,c,d⟩ := stable u le
    rcases side with rfl|rfl; exact ⟨a,d⟩; exact ⟨c,b⟩

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open ProbeClock PairFrame TrailTransfer RelayCover CircleCut CheckCycles
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}

variable (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c)
include h

theorem link_iff (p) : Core ids r x ℓ (G.link p) ↔ Core ids r x ℓ p := by
  exact ⟨fun co => G.link_involutive p ▸ cross ρ h co,cross ρ h⟩

theorem original_iff (p) : Core ids r x ℓ (partner (pairsOf G x) p) ↔ Core ids r x ℓ p := by
  exact ⟨fun co => (TrailMate.mate (pp := pairsOf G x) h.valid.1 p).2 ▸ paired ρ h co,paired ρ h⟩

theorem old {p q} (same : SameCircuit (pairsOf G x) p q) : Core ids r x ℓ p ↔ Core ids r x ℓ q := by
  induction same with
  | refl => rfl
  | rel p q e => rcases e with rfl|rfl; exact (link_iff ρ h p).symm; exact (original_iff ρ h p).symm
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ l r => exact l.trans r

include a

theorem partner_iff (p : G.Port) : Core ids r x ℓ (partner (rep x ℓ c) p) ↔ Core ids r x ℓ p := by
  by_cases eq : p.1 = ℓ
  · refine iff_of_true (Or.inl ?_) (Or.inl eq); unfold partner; split <;> exact eq
  · unfold partner rep; rw [Function.update_of_ne eq]; exact original_iff ρ h p

theorem lift {p q} (same : SameCircuit (pairsOf G x) p q) : SameCircuit (rep x ℓ c) p q := by
  induction same with
  | refl => exact .refl _
  | rel z w hzw =>
    rcases hzw with e|e
    · exact .rel _ _ (Or.inl e)
    · subst w; obtain ⟨v,i⟩ := z; by_cases hv : v = ℓ
      · subst v; unfold partner; split <;> exact rootConnected ρ h a _ _
      · exact .rel _ _ (Or.inr (by simp [partner,rep,hv]))
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

theorem connect {p q} (left : Core ids r x ℓ p) (right : Core ids r x ℓ q) : SameCircuit (rep x ℓ c) p q := by
  have toRoot (z : G.Port) (co : Core ids r x ℓ z) : ∃ i, SameCircuit (rep x ℓ c) z ⟨ℓ,i⟩ := by
    obtain ⟨⟨v,i⟩,s,nr⟩ := h.valid.2.1 z
    have e : v = ℓ := host ρ h ((old ρ h s).mp co) nr; subst v
    exact ⟨i,lift ρ h a s⟩
  obtain ⟨i,l⟩ := toRoot p left; obtain ⟨j,r⟩ := toRoot q right
  exact .trans _ _ _ l (.trans _ _ _ (rootConnected ρ h a i j) (.symm _ _ r))

theorem escape {p} (outside : ¬ Core ids r x ℓ p) : ∃ q, SameCircuit (rep x ℓ c) p q ∧ r ≤ ids q.1 := by
  obtain ⟨q,s,nr⟩ := h.valid.2.1 p
  refine ⟨q,lift ρ h a s,?_⟩
  by_contra! lt; change r ≤ ids q.1 + 1 at nr; have hl := h.localLeader.1
  exact outside ((old ρ h s).mpr (Or.inl (h.unique (by omega))))

theorem colors (p : G.Port) (co : Core ids r x ℓ p) :
    (Clockwise ρ t (G.link p) ↔ ¬ Clockwise ρ t p) ∧ (Clockwise ρ t (partner (rep x ℓ c) p) ↔ ¬ Clockwise ρ t p) := by
  obtain ⟨s,w,l⟩ := painted ρ h a p co
  unfold Split at s; unfold Clockwise; rw [w,l]; omega

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open Function PairFrame CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}
    (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c)

def PortCW (ℓ : G.V) (t : ℕ) (p : G.Port) := Core ids r x ℓ p ∧ Clockwise ρ t p

def Border (ids : G.V → ℕ) (r : ℕ) (x : ∀ v, CIO G v) (ℓ v : G.V) :=
  ∃ i, ¬ Core ids r x ℓ ⟨v,i⟩

include h a

theorem nextCW {p} (cp : PortCW ρ ℓ t p) : PortCW ρ ℓ t (nextOut (rep x ℓ c) p) := by
  have across := cross ρ h cp.1
  exact ⟨(partner_iff ρ h a _).mpr across, (colors ρ h a _ across).2.mpr
    (fun q => (colors ρ h a _ cp.1).1.mp q cp.2)⟩

theorem orbit {p q} (start : PortCW ρ ℓ t p) (stop : PortCW ρ ℓ t q) :
    let f := nextOut (rep x ℓ c)
    ∃ n < minimalPeriod f p, f^[n] p = q := by
  classical
  let pp := rep x ℓ c; let f := nextOut pp
  have pair := pairing ρ h a
  have inj : Injective f := (show Involutive (partner pp) from fun i => (TrailMate.mate pair i).2).injective.comp G.link_involutive.injective
  let seen (y : G.Port) := ∃ n : ℕ, f^[n] p = y
  have cycle (y) : seen y ↔ seen (f y) := by
    constructor
    · rintro ⟨n,rfl⟩; exact ⟨n+1,iterate_succ_apply' f n _⟩
    · rintro ⟨n,e⟩
      have pos := minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts p)
      have add : f^[n + minimalPeriod f p] p = f y := by
        rw [iterate_add_apply,show f^[minimalPeriod f p] p = p from isPeriodicPt_minimalPeriod f p,e]
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n + minimalPeriod f p ≠ 0 by omega)
      rw [hk,iterate_succ_apply'] at add; exact ⟨k,inj add⟩
  let chosen (z) := if Clockwise ρ t z then z else partner pp z
  let property (z) := Core ids r x ℓ z ∧ seen (chosen z)
  have pairStep (z) (co : Core ids r x ℓ z) : chosen (partner pp z) = chosen z := by
    have swap : Clockwise ρ t (partner pp z) ↔ ¬ Clockwise ρ t z := (colors ρ h a _ co).2
    by_cases e : Clockwise ρ t z <;> simp [chosen,swap,e]
    exact (TrailMate.mate pair z).2
  have across (z) (co : Core ids r x ℓ z) (yes : Clockwise ρ t z) : seen (chosen z) ↔ seen (chosen (G.link z)) := by
    simpa [chosen,yes,(colors ρ h a z co).1,f,nextOut] using cycle z
  have move (z) (co : Core ids r x ℓ z) : seen (chosen z) ↔ seen (chosen (G.link z)) := by
    by_cases e : Clockwise ρ t z
    · exact across _ co e
    · simpa only [G.link_involutive z] using (across _ (cross ρ h co) ((colors ρ h a _ co).1.mpr e)).symm
  have same {u v} (path : SameCircuit pp u v) : property u ↔ property v := by
    induction path with
    | refl => rfl
    | rel z w step =>
      rcases step with rfl|rfl
      · unfold property; rw [link_iff ρ h z]; exact and_congr_right (move z)
      · have eq : Core ids r x ℓ (partner pp z) ↔ Core ids r x ℓ z := partner_iff ρ h a z
        unfold property; rw [eq]; apply and_congr_right; intro hz; rw [pairStep _ hz]
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r
  have initial : property p := ⟨start.1,0,by simp [chosen,start.2]⟩
  obtain ⟨n,e⟩ := ((same (connect ρ h a start.1 stop.1)).mp initial).2
  have eq : chosen q = q := if_pos stop.2
  exact ⟨n % minimalPeriod f p,Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts p)),
    iterate_mod_minimalPeriod_eq.trans (e.trans eq)⟩

theorem boundaryPort : ∃ p, PortCW ρ ℓ t p ∧ Border ids r x ℓ p.1 := by
  obtain ⟨v,⟨i,core⟩,outside⟩ := shared ρ h
  let p : G.Port := ⟨v,i⟩
  by_cases e : Clockwise ρ t p
  · exact ⟨p,⟨core,e⟩,outside⟩
  · have co := (partner_iff ρ h a p).mpr core
    refine ⟨_,⟨co,(colors ρ h a p core).2.mpr e⟩,?_⟩
    unfold partner; split <;> exact outside

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open Function PairFrame CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}
    {j : Fin (G.deg ℓ)}

/-- Number virtual pairs, not hosts. `k` is the first pair on a host
also containing an exterior pair. The entry numbered n repeats the root. -/
structure Walk (ℓ : G.V) (t : ℕ) (c : Env (G.deg ℓ)) (j : Fin (G.deg ℓ)) where
  n : ℕ
  k : ℕ
  p : ℕ → G.Port
  pos : 0 < k
  bound : k < n
  root : p 0 = ⟨ℓ,j⟩
  wrap : p n = p 0
  succ : ∀ i, p (i+1) = nextOut (rep x ℓ c) (p i)
  cw : ∀ i, PortCW ρ ℓ t (p i)
  span : ∀ q, PortCW ρ ℓ t q → ∃ i < n, p i = q
  unique : ∀ i l, i < n → l < n → p i = p l → i = l
  witness : Border ids r x ℓ (p k).1
  before : ∀ i < k, ¬ Border ids r x ℓ (p i).1

variable (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c)
include h a

theorem walk (first : Clockwise ρ t ⟨ℓ,j⟩) : Nonempty (Walk ρ ℓ t c j) := by
  classical
  let p : G.Port := ⟨ℓ,j⟩; let f := nextOut (rep x ℓ c)
  have root : PortCW ρ ℓ t p := ⟨Or.inl rfl,first⟩
  have all (i : ℕ) : PortCW ρ ℓ t (f^[i] p) := by
    induction i with
    | zero => exact root
    | succ i ih => rw [iterate_succ_apply']; exact nextCW ρ h a ih
  have ex : ∃ i : ℕ, Border ids r x ℓ (f^[i] p).1 := by
    obtain ⟨z,cw,b⟩ := boundaryPort ρ h a
    obtain ⟨i,_,e⟩ := orbit ρ h a root cw; exact ⟨i,by change f^[i] p = z at e; rw [e]; exact b⟩
  let k := Nat.find ex
  have border : Border ids r x ℓ (f^[k] p).1 := Nat.find_spec ex
  have pos : 0 < k := by
    by_contra! no; rw [Nat.eq_zero_of_le_zero no] at border
    obtain ⟨i,none⟩ := border; exact none (Or.inl rfl)
  have bound : k < minimalPeriod f p := by
    obtain ⟨i,lt,eq⟩ := orbit ρ h a root (all k)
    exact lt_of_le_of_lt (Nat.find_min' ex (m := i) (by change f^[i] p = f^[k] p at eq; rw [eq]; exact border)) lt
  exact ⟨⟨minimalPeriod f p,k,fun i => f^[i] p,pos,bound,rfl,isPeriodicPt_minimalPeriod f p,
    fun i => iterate_succ_apply' f i _,all,fun _ cw => orbit ρ h a root cw,
    fun _ _ hi hl => (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hl).mp,border,fun _ lt => Nat.find_min ex lt⟩⟩

theorem incoming (w : Walk ρ ℓ t c j) (i) : partner (rep x ℓ c) (w.p (i+1)) = G.link (w.p i) := by
  rw [w.succ]; exact (TrailMate.mate (pairing ρ h a) _).2

end EulerianLE.MixedZone

namespace EulerianLE.FourWaves

/-- Index the edges clockwise from the initiator. A i means the clockwise
send on edge i, B i its reverse. The reflector is vertex k. -/
structure Order (n k : ℕ) (A B : ℕ → Prop) : Prop where
  pos : 0 < k
  bound : k < n
  advance : ∀ i, i+1 < n → i+1 ≠ k → A (i+1) → A i
  retreat : ∀ i, i+1 < n → i+1 ≠ k → B i → B (i+1)
  front : B (k-1) → A (k-1)
  turn : B (n-1) → B 0
  back : A k → B k

variable {n k : ℕ} {A B : ℕ → Prop}

private theorem down (h : Order n k A B) {i l : ℕ} (le : i ≤ l) (lt : l < n)
    (band : l < k ∨ k ≤ i) (hit : A l) : A i := by
  induction l,le using Nat.le_induction with
  | base => exact hit
  | succ l il ih => exact ih (by omega) (by omega) (h.advance l lt (by omega) hit)

private theorem up (h : Order n k A B) {i l : ℕ} (le : i ≤ l) (lt : l < n)
    (band : l < k ∨ k ≤ i) (hit : B i) : B l := by
  induction l,le using Nat.le_induction with
  | base => exact hit
  | succ l il ih => exact h.retreat l lt (by omega) (ih (by omega) (by omega))

/-- Exclude a reverse first arrival, without choosing a global scheduler
or naming the time at which the first arm is traversed. -/
theorem first (h : Order n k A B) :
    (∀ i < k, B i → A i) ∧ (∀ i, k ≤ i → i < n → A i → B i) ∧
    (B k → B (k-1)) ∧ (A (n-1) → B (n-1)) := by
  have pos := h.pos; have bound := h.bound
  have back (i) (le : k ≤ i) (lt : i < n) (a : A i) : B i :=
    up h le lt (Or.inr le_rfl) (h.back (down h le lt (Or.inr le_rfl) a))
  refine ⟨?_,back,?_,back _ (by omega) (by omega)⟩
  · intro i lt b; apply down h (l := k-1) (by omega) (by omega) (by omega)
    exact h.front (up h (by omega) (by omega) (by omega) b)
  · intro b; apply up h (i := 0) (by omega) (by omega) (by omega)
    exact h.turn (up h (by omega) (by omega) (by omega) b)

/-- For eventual sends the same implications hold in the other direction:
first along the short arm and back, then along the complementary arm and back. -/
theorem complete (pos : 0 < k) (bound : k < n) (start : A 0)
    (advance : ∀ i, i+1 < n → i+1 ≠ k → A i → A (i+1))
    (retreat : ∀ i, i+1 < n → i+1 ≠ k → B (i+1) → B i)
    (front : A (k-1) → B (k-1)) (turn : B 0 → B (n-1)) (back : B k → A k) :
    ∀ i < n, A i ∧ B i := by
  have left (i) (lt : i < k) : A i := by
    induction i with
    | zero => exact start
    | succ i ih => exact advance i (by omega) (by omega) (ih (by omega))
  have rev {l} (lt : l < n) (hit : B l) (i) (le : i ≤ l) (band : l < k ∨ k ≤ i) : B i := by
    induction l,le using Nat.le_induction with
    | base => exact hit
    | succ l il ih => exact ih (by omega) (retreat l lt (by omega) hit) (by omega)
  have firstBack (i) (lt : i < k) : B i := rev (l := k-1) (by omega) (front (left _ (by omega))) i (by omega) (by omega)
  have second (i) (le : k ≤ i) (lt : i < n) : B i := rev (l := n-1) (by omega) (turn (firstBack _ pos)) i (by omega) (by omega)
  intro i lt; rcases lt_or_ge i k with e|e
  · exact ⟨left i e,firstBack i e⟩
  · refine ⟨?_,second i e lt⟩
    induction i,e using Nat.le_induction with
    | base => exact back (second k le_rfl bound)
    | succ i ki ih => exact advance i lt (by omega) (ih (by omega))

end EulerianLE.FourWaves

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ}

inductive Role where
  | outside | root | forward | reflector | backward
  deriving DecidableEq

def Role.bit : Role → Bool
  | .reflector => true
  | _ => false

def Role.cls : Role → PortClass
  | .outside => .counting
  | _ => .nonCounting

def Goal (R : Role) (k l u v : ℕ) :=
  if R = .outside then k = 2 ∧ l = 2 ∧ u = 2 ∧ v = 2 else k = 3 ∧ l = 1 ∧ u = 1 ∧ v = 3

/-- k,l count consumptions at i,j and u,v sends at i,j, including the
probe. Only the initiator may send the third pulse without first receiving.
The reflector interchanges the two response dependencies. -/
def Paid (R : Role) (k l u v : ℕ) := R ≠ .outside →
  u ≤ 1 ∧ v ≤ 3 ∧ (0 < u → if R = .reflector then 2 < k else 0 < l) ∧
  (2 < v → R ≠ .root → if R = .reflector then 0 < l else 2 < k)

def MayI (R : Role) (k u : ℕ) :=
  if R = .outside then k < 2 ∧ (1 ≤ k → 0 < u)
  else k < 3 ∧ (2 ≤ k → R = .root ∨ R = .backward → 0 < u)

def MayJ (R : Role) (l u v : ℕ) :=
  if R = .outside then l < 2 ∧ (1 ≤ l → 0 < v)
  else l < 1 ∧ 2 ≤ v ∧ (R = .forward → 2 < v) ∧ (R = .reflector → 0 < u)

/-- Disabled rows that are still in the parallel region. If an exterior
pair has full counts it must have exited rather than being stuck here. -/
def Wait (R : Role) (k l u v : ℕ) := ¬ Goal R k l u v ∧ (R ≠ .outside →
  (R = .root → 2 < v) ∧ (0 < l → R ≠ .reflector → 0 < u) ∧
  (2 < k → R ≠ .reflector → 2 < v) ∧ (R = .reflector → (2 < k → 0 < u) ∧ (0 < l → 2 < v)))

structure Mark where
  cls : Bool := false
  post : Bool := false
  peek : Bool := false

def Mark.Stored (b : Mark) (R : Role) (i j : Fin d) (s : Store d) :=
  (R = .outside → s.qcls i ≠ .nonCounting ∧ s.qcls j ≠ .nonCounting) ∧
  (b.cls = true → s.qcls i = R.cls ∧ s.qcls j = R.cls) ∧
  (b.post = true → s.qout i = some (.one R.bit) ∧ s.qout j = some (.one R.bit))

def Unchanged (R : Role) (i j : Fin d) (z w : Store d) :=
  w.pi = z.pi ∧ w.result = z.result ∧ (∀ p, w.qcls p = z.qcls p ∨ w.qcls p = R.cls) ∧ ∀ p, p ≠ i → p ≠ j → w.qout p = z.qout p ∧ w.qcls p = z.qcls p

theorem same {R : Role} (i j : Fin d) (z : Store d) : Unchanged R i j z z := ⟨rfl,rfl,fun _ => Or.inl rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩

def busy (z : Store d) := z.pi.any fun b => decide (z.qcls b.1 ≠ .nonCounting)

def Need (R : Role) (z : Store d) := (R = .forward → busy z = false) ∧ (R = .reflector → busy z = true)

abbrev Next (d : ℕ) := ℕ → ℕ → ℕ → ℕ → Mark → St d → Prop

def Rule (i j : Fin d) (R : Role) (relay : Bool) (nxt : Next d) (k l u v : ℕ) (b : Mark) (z : Env d) : BStep d (Store d) → Prop
  | .finished => Goal R k l u v ∧ b.post = true ∧ (relay = true → b.cls = true)
  | .halt => False
  | .tau w s => w.sig = z.sig ∧ Unchanged R i j z.store w.store ∧ ∃ a : Mark,
      a.Stored R i j w.store ∧ (a.peek = true → b.peek = true) ∧ nxt k l u v a s
  | .send p w s => w.store = z.store ∧ w.sig = Function.update z.sig p (z.sig p + 1) ∧
      ((p = i ∧ Paid R k l (u+1) v ∧ nxt k l (u+1) v b s) ∨
       (p = j ∧ Paid R k l u (v+1) ∧ nxt k l u (v+1) b s))
  | .block g f => g.need = 1 ∧ (∀ p ∈ g.ports, p = i ∨ p = j) ∧ Wait R k l u v ∧
      (relay = true → R ≠ .outside → 2 ≤ k → b.cls = true) ∧
      (MayI R k u ∧ (R ≠ .outside ∨ i ∈ g.ports) → i ∈ g.ports ∧ (f i).1.store = z.store ∧ (f i).1.sig = z.sig ∧
        nxt (if g.take then k+1 else k) l u v {b with peek := !g.take} (f i).2) ∧
      (MayJ R l u v ∧ (R ≠ .outside ∨ j ∈ g.ports) → j ∈ g.ports ∧ (f j).1.store = z.store ∧ (f j).1.sig = z.sig ∧
        nxt k (if g.take then l+1 else l) u v {b with peek := !g.take} (f j).2)

def Script (i j : Fin d) (R : Role) (relay : Bool) : ℕ → Next d
  | 0 => fun k l u v b s => s = [] ∧ Goal R k l u v ∧ b.post = true ∧ (relay = true → b.cls = true)
  | n+1 => fun k l u v b s => ∀ z : Env d, z.sig i = u → z.sig j = v → b.Stored R i j z.store →
      (relay = true → b.peek = true → 2 ≤ k → Need R z.store) → Rule i j R relay (Script i j R relay n) k l u v b z (bstep z s)

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {R : Role} {relay : Bool} {n k l u v : ℕ}

def bare (r : Bool) : Mark := {cls := r}
def held (r : Bool) : Mark := {cls := r,peek := true}
def posted (r : Bool) : Mark := {cls := r,post := true}

private theorem sides (i j : Fin d) : ∀ p ∈ ({i,j} : Finset (Fin d)), p = i ∨ p = j := by simp

private theorem returned (ends : a = (i,j) ∨ a = (j,i)) (done : Goal R k l u v) :
    Script i j R relay (n+3) k l u v (bare relay) (AtOR a i j (.ret (.one R.bit))) := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare relay,h,id,?_⟩
  intro w _ _ ok _
  have fr : Unchanged R i j w.store (setOut a (.one R.bit) w.store) := by
    refine ⟨rfl,rfl,fun _ => Or.inl rfl,?_⟩; intro p pi pj
    rcases ends with rfl|rfl <;> simp [setOut,pi,pj]
  refine ⟨rfl,fr,posted relay,⟨ok.1,ok.2.1,?_⟩,id,?_⟩
  · intro _; change (setOut a (.one R.bit) w.store).qout i = some (.one R.bit) ∧ (setOut a (.one R.bit) w.store).qout j = some (.one R.bit)
    rcases ends with rfl|rfl <;> simp [setOut,Function.update]
  · intro y _ _ hw _; refine ⟨rfl,same _ _ _,posted relay,hw,id,?_⟩
    cases n with
    | zero => exact ⟨rfl,done,rfl,id⟩
    | succ n => intro _ _ _ _ _; exact ⟨done,rfl,id⟩

private theorem initiate (i j : Fin d) (ne : j ≠ i) :
    Script i j .root false 10 2 0 0 2 (bare false) [.code (.orCall .initiator i j (Finish (i,j)))] := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare false,h,id,?_⟩
  intro z _ _ _ _; refine ⟨rfl,rfl,Or.inr ⟨rfl,by simp [Paid],?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,sides _ _,by simp [Wait,Goal],by simp,by simp [MayI],fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
  change Script i j .root false 7 2 0 0 3 (held false) (AtOR (i,j) i j (if j = i then .i6 else .i11))
  rw [if_neg ne]
  intro z _ _ _ _; refine ⟨rfl,by simp,by simp [Wait,Goal],by simp,by simp [MayI],fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,rfl,Or.inl ⟨rfl,by simp [Paid],?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,by simp,by simp [Wait,Goal],by simp,fun _ => ⟨by simp,rfl,rfl,?_⟩,by simp [MayJ]⟩
  exact returned (n := 1) (R := .root) (Or.inl rfl) (by simp [Goal])

private theorem reflect (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j .reflector true 9 2 0 0 2 (bare true) [.code (Call a i j true)] := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare true,h,id,?_⟩
  intro z _ _ _ _; refine ⟨rfl,sides _ _,by simp [Wait,Goal],by simp [bare],fun _ => ⟨by simp,rfl,rfl,?_⟩,by simp [MayJ]⟩
  change Script i j .reflector true 7 2 0 0 2 (held true) (AtOR a i j (if i = j ∨ true = false then .f1 i else .p11))
  rw [if_neg (by simp [ne])]
  intro z _ _ _ _; refine ⟨rfl,by simp,by simp [Wait,Goal],by simp [held],fun _ => ⟨by simp,rfl,rfl,?_⟩,by simp [MayJ]⟩
  intro z _ _ _ _; refine ⟨rfl,rfl,Or.inl ⟨rfl,by simp [Paid],?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,by simp,by simp [Wait,Goal],by simp [held],by simp [MayI],fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,rfl,Or.inr ⟨rfl,by simp [Paid],?_⟩⟩
  exact returned (n := 0) (R := .reflector) ends (by simp [Goal])

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {R : Role} {relay : Bool} {k l u v : ℕ}

private theorem firstI (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i))
    (shape : (R = .forward ∧ k = 2 ∧ l = 0 ∧ u = 0 ∧ v = 2) ∨ (R = .outside ∧ k = 1 ∧ l = 1 ∧ u = 1 ∧ v = 1)) :
    Script i j R relay 7 k l u v (held relay) (AtOR a i j (.f1 i)) := by
  intro z _ _ _ _; refine ⟨rfl,by simp,?_,fun h _ _ => h,fun _ => ⟨by simp,rfl,rfl,?_⟩,?_⟩
  · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
  · change Script i j R relay 6 (k+1) l u v (bare relay) (AtOR a i j (.f1s i (if i = i then 1 else 0)))
    rw [if_pos rfl]; intro c _ _ _ _
    simp only [AtOR,bstep,orStep,BStep.sendAt,if_true,Rule]
    refine ⟨trivial,trivial,Or.inr ⟨trivial,?_,?_⟩⟩
    · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Paid]
    · intro y _ _ _ _; refine ⟨rfl,sides _ _,?_,fun h _ _ => h,?_,fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
      · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
      · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayI]
      · change Script i j R relay 4 (k+1) (l+1) u (v+1) (bare relay) (AtOR a i j (.f2s j (1 + if j = i then 1 else 0)))
        rw [if_neg ne.symm]; intro w _ _ _ _
        simp only [AtOR,bstep,orStep,BStep.sendAt,ne.symm,if_false,Rule]
        refine ⟨trivial,trivial,Or.inl ⟨trivial,?_,?_⟩⟩
        · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Paid]
        · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
          · exact returned (R := .forward) (n := 0) ends (by simp [Goal])
          · exact returned (R := .outside) (n := 0) ends (by simp [Goal])
  · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayJ,ne.symm]

private theorem firstJ (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i))
    (shape : (R = .backward ∧ k = 2 ∧ l = 0 ∧ u = 0 ∧ v = 2) ∨ (R = .outside ∧ k = 1 ∧ l = 1 ∧ u = 1 ∧ v = 1)) :
    Script i j R relay 7 k l u v (held relay) (AtOR a i j (.f1 j)) := by
  intro z _ _ _ _; refine ⟨rfl,by simp,?_,fun h _ _ => h,?_,fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
  · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
  · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayI,ne]
  · change Script i j R relay 6 k (l+1) u v (bare relay) (AtOR a i j (.f1s j (if j = i then 1 else 0)))
    rw [if_neg ne.symm]; intro c _ _ _ _
    simp only [AtOR,bstep,orStep,BStep.sendAt,ne.symm,if_false,Rule]
    refine ⟨trivial,trivial,Or.inl ⟨trivial,?_,?_⟩⟩
    · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Paid]
    · intro y _ _ _ _; refine ⟨rfl,sides _ _,?_,fun h _ _ => h,fun _ => ⟨by simp,rfl,rfl,?_⟩,?_⟩
      · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
      · change Script i j R relay 4 (k+1) (l+1) (u+1) v (bare relay) (AtOR a i j (.f2s i (0 + if i = i then 1 else 0)))
        rw [if_pos rfl]; intro w _ _ _ _
        simp only [AtOR,bstep,orStep,BStep.sendAt,if_true,Rule]
        refine ⟨trivial,trivial,Or.inr ⟨trivial,?_,?_⟩⟩
        · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Paid]
        · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
          · exact returned (R := .backward) (n := 0) ends (by simp [Goal])
          · exact returned (R := .outside) (n := 0) ends (by simp [Goal])
      · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayJ]

private theorem participant (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i))
    (shape : ((R = .forward ∨ R = .backward) ∧ k = 2 ∧ l = 0 ∧ u = 0 ∧ v = 2) ∨
      (R = .outside ∧ k = 1 ∧ l = 1 ∧ u = 1 ∧ v = 1)) :
    Script i j R relay 9 k l u v (bare relay) [.code (Call a i j false)] := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare relay,h,id,?_⟩
  intro w _ _ _ _; refine ⟨rfl,sides _ _,?_,fun h _ _ => h,fun ok => ⟨by simp,rfl,rfl,?_⟩,fun ok => ⟨by simp,rfl,rfl,?_⟩⟩
  · rcases shape with ⟨rfl|rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
  · change Script i j R relay 7 k l u v (held relay) (AtOR a i j (if i = j ∨ false = false then .f1 i else .p11))
    rw [if_pos (Or.inr rfl)]; apply firstI ne ends
    rcases shape with ⟨rfl|rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayI] at ok ⊢
  · change Script i j R relay 7 k l u v (held relay) (AtOR a i j (if j = j ∨ false = false then .f1 j else .p11))
    rw [if_pos (Or.inl rfl)]; apply firstJ ne ends
    rcases shape with ⟨rfl|rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayJ] at ok ⊢

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {R : Role}

private def read (a : Fin d × Fin d) (i j p : Fin d) : Code d (Store d) := .get fun c =>
  Call a i j (decide (p = i) && busy c.store)

private theorem assign (ends : a = (i,j) ∨ a = (j,i)) (R : Role) (s : Store d) :
    Unchanged R i j s (setQcls a R.cls s) ∧ (bare true).Stored R i j (setQcls a R.cls s) := by
  constructor
  · refine ⟨rfl,rfl,?_,?_⟩
    · intro p; simp only [setQcls,Function.update_apply]; split_ifs <;> simp
    · intro p pi pj; rcases ends with rfl|rfl <;> simp [setQcls,pi,pj]
  · rcases ends with rfl|rfl <;> cases R <;> simp [Mark.Stored,Role.cls,bare,setQcls,Function.update]

private theorem readI (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) (role : R = .forward ∨ R = .reflector) :
    Script i j R true 10 2 0 0 2 (held true) [.code (read a i j i)] := by
  intro z _ _ h b; refine ⟨rfl,same _ _ _,bare true,⟨h.1,h.2.1,by simp [bare]⟩,by simp [bare],?_⟩
  have ok := b rfl rfl le_rfl
  change Script i j R true 9 2 0 0 2 (bare true) [.code (Call a i j (decide (i = i) && busy z.store))]
  rcases role with rfl|rfl
  · rw [ok.1 rfl,Bool.and_false]; exact participant ne ends (by simp)
  · simp only [ok.2 rfl,decide_true,eq_self,Bool.true_and]; exact reflect ne ends

private theorem readJ (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j .backward true 10 2 0 0 2 (held true) [.code (read a i j j)] := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare true,⟨h.1,h.2.1,by simp [bare]⟩,by simp [bare],?_⟩
  change Script i j .backward true 9 2 0 0 2 (bare true) [.code (Call a i j (decide (j = i) && busy z.store))]
  rw [decide_eq_false ne.symm,Bool.false_and]; exact participant ne ends (by simp)

private theorem double (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) (role : R = .forward ∨ R = .reflector ∨ R = .backward) :
    Script i j R true 12 2 0 0 2 (bare false) [.code (.set (setQcls a .nonCounting) (.waitAt 1 {i,j} (read a i j)))] := by
  intro z _ _ _ _
  have update := assign ends R z.store
  rw [show R.cls = .nonCounting by rcases role with rfl|rfl|rfl <;> rfl] at update
  refine ⟨rfl,update.1,bare true,update.2,id,?_⟩
  intro w _ _ _ _; refine ⟨rfl,sides _ _,?_,by simp [bare],fun ok => ⟨by simp,rfl,rfl,?_⟩,fun ok => ⟨by simp,rfl,rfl,?_⟩⟩
  · rcases role with rfl|rfl|rfl <;> simp [Wait,Goal]
  · apply readI ne ends; rcases role with rfl|rfl|rfl <;> simp [MayI] at ok ⊢
  · rcases role with rfl|rfl|rfl <;> first | exact readJ ne ends | simp [MayJ] at ok

private def classify (i j : Fin d) : Code d (Store d) := .get fun c =>
  if c.sig i = 1 ∧ c.sig j = 1 then .set (setQcls (i,j) .counting) (Call (i,j) j i false)
  else
    let cw := if c.sig i = 2 then i else j
    .set (setQcls (i,j) .nonCounting) <| .waitAt 1 {i,j} (read (i,j) (if cw=i then j else i) cw)

private theorem inside (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) (role : R = .forward ∨ R = .reflector ∨ R = .backward) :
    Script i j R true 13 2 0 0 2 (bare false) [.code (classify a.1 a.2)] := by
  intro z hi hj h _; refine ⟨rfl,same _ _ _,bare false,h,id,?_⟩
  rcases ends with rfl|rfl
  · simpa [hi,hj,ne.symm] using (double ne (Or.inl rfl) role)
  · simpa [hi,hj,Finset.pair_comm j i] using (double ne (Or.inr rfl) role)

private theorem outside (ne : i ≠ j) :
    Script i j .outside true 11 1 1 1 1 (bare false) [.code (classify j i)] := by
  intro z hi hj h _; refine ⟨rfl,same _ _ _,bare false,h,id,?_⟩
  simp only [hi,hj,and_self,if_true]
  intro w _ _ _ _; have update := assign (i := i) (j := j) (Or.inr rfl) .outside w.store
  refine ⟨rfl,update.1,bare true,update.2,id,?_⟩
  exact participant ne (Or.inr rfl) (by simp)

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {R : Role} {n k l : ℕ}

private def fwd (i j : Fin d) (b : Code d (Store d)) : Code d (Store d) :=
  .consumeAt {i,j} fun p => .send (if p=i then j else i) b

private theorem probe {b : Code d (Store d)} (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i))
    (nr : R ≠ .root) (small : k+l < 2) (safe : R ≠ .outside → l = 0)
    (left : MayI R k l → Script i j R true n (k+1) l l (k+1) (bare false) [.code b])
    (right : MayJ R l l k → Script i j R true n k (l+1) (l+1) k (bare false) [.code b]) :
    Script i j R true (n+2) k l l k (bare false) [.code (fwd a.1 a.2 b)] := by
  have li : (if i = a.1 then a.2 else a.1) = j := by rcases ends with rfl|rfl <;> simp [ne]
  have lj : (if j = a.1 then a.2 else a.1) = i := by rcases ends with rfl|rfl <;> simp [ne.symm]
  intro z _ _ _ _; refine ⟨rfl,?_,?_,fun _ _ hk => by omega,?_,?_⟩
  · rcases ends with rfl|rfl <;> simp [or_comm]
  · rcases (show (k=0 ∧ l=0) ∨ (k=1 ∧ l=0) ∨ (k=0 ∧ l=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals cases R <;> simp [Wait,Goal] at nr safe ⊢
  · intro ok; refine ⟨?_,rfl,rfl,?_⟩
    · rcases ends with rfl|rfl <;> simp
    · change Script i j R true (n+1) (k+1) l l k (bare false) [.code (.send (if i = a.1 then a.2 else a.1) b)]
      rw [li]; intro w _ _ _ _; refine ⟨rfl,rfl,Or.inr ⟨rfl,?_,left ok.1⟩⟩
      intro co; have := safe co; refine ⟨by omega,by omega,fun x => (by omega),fun x => (by omega)⟩
  · intro ok; refine ⟨?_,rfl,rfl,?_⟩
    · rcases ends with rfl|rfl <;> simp
    · change Script i j R true (n+1) k (l+1) l k (bare false) [.code (.send (if j = a.1 then a.2 else a.1) b)]
      rw [lj]; intro w _ _ _ _; refine ⟨rfl,rfl,Or.inl ⟨rfl,?_,right ok.1⟩⟩
      intro co; have h := ok.1; rw [MayJ,if_neg co] at h; omega

theorem relayCore (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) (role : R = .forward ∨ R = .reflector ∨ R = .backward) :
    Script i j R true 17 0 0 0 0 (bare false) [.code (relayBranch a)] := by
  change Script i j R true 17 0 0 0 0 (bare false) [.code (fwd a.1 a.2 (fwd a.1 a.2 (classify a.1 a.2)))]
  have nr : R ≠ .root := by rcases role with rfl|rfl|rfl <;> simp
  have co : R ≠ .outside := by rcases role with rfl|rfl|rfl <;> simp
  refine probe ne ends nr (by decide) (fun _ => rfl) (fun _ => ?_) (by simp [MayJ,co])
  exact probe ne ends nr (by decide) (fun _ => rfl) (fun _ => inside ne ends role) (by simp [MayJ,co])

theorem relayOutside (ne : i ≠ j) :
    Script i j .outside true 15 0 0 0 0 (bare false) [.code (relayBranch (j,i))] := by
  change Script i j .outside true 15 0 0 0 0 (bare false) [.code (fwd j i (fwd j i (classify j i)))]
  have ends : (j,i) = (i,j) ∨ (j,i) = (j,i) := Or.inr rfl
  refine probe ne ends (by decide) (by decide) (by simp) (fun _ => ?_) (fun _ => ?_)
  · exact probe ne ends (by decide) (by decide) (by simp) (by simp [MayI]) (fun _ => outside ne)
  · exact probe ne ends (by decide) (by decide) (by simp) (fun _ => outside ne) (by simp [MayJ])

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame
variable {d : ℕ} {i j p : Fin d} {R : Role} {relay : Bool} {q r s : Fin d → ℕ}
    {st st' : St d} {c z : Env d}

structure Cell (i j : Fin d) (R : Role) (relay : Bool) (q r s : Fin d → ℕ) (w : Store d) (st : St d) : Prop where
  paid : Paid R (r i) (r j) (s i) (s j)
  line : ∃ n b, Script i j R relay n (r i) (r j) (s i) (s j) b st ∧ b.Stored R i j w ∧ (b.peek = true → 0 < q i + q j)

structure Permit (i j : Fin d) (R : Role) (relay : Bool) (q r s : Fin d → ℕ) (w : Store d) : Prop where
  left : 0 < q i → MayI R (r i) (s i)
  right : 0 < q j → MayJ R (r j) (s i) (s j)
  bit : relay = true → 0 < q i + q j → 2 ≤ r i → Need R w

theorem move {q' r' s' : Fin d → ℕ} {v w : Store d} (h : Cell i j R relay q r s v st)
    (qi : q i ≤ q' i) (qj : q j ≤ q' j) (ri : r' i = r i) (rj : r' j = r j) (si : s' i = s i) (sj : s' j = s j)
    (oi : w.qout i = v.qout i ∧ w.qcls i = v.qcls i) (oj : w.qout j = v.qout j ∧ w.qcls j = v.qcls j) :
    Cell i j R relay q' r' s' w st := by
  obtain ⟨n,b,sc,ok,res⟩ := h.line
  refine ⟨by rw [ri,rj,si,sj]; exact h.paid,n,b,by rwa [ri,rj,si,sj],?_,fun e => (res e).trans_le (Nat.add_le_add qi qj)⟩
  simpa only [Mark.Stored,oi.1,oi.2,oj.1,oj.2] using ok

private theorem observe (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store) :
    ∃ n b, Rule i j R relay (Script i j R relay n) (r i) (r j) (s i) (s j) b c (bstep c st) ∧
    b.Stored R i j c.store ∧ (b.peek = true → 0 < q i + q j) := by
  obtain ⟨n,b,sc,holds,res⟩ := h.line
  cases n with
  | zero => obtain ⟨rfl,v⟩ := sc; exact ⟨0,b,v,holds,res⟩
  | succ n => exact ⟨n,b,sc c (congrFun sig _) (congrFun sig _) holds (fun rel e => ok.bit rel (res e)),holds,res⟩

theorem tau (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store)
    (eq : bstep c st = .tau z st') : Unchanged R i j c.store z.store ∧ z.sig = s ∧ Cell i j R relay q r s z.store st' := by
  obtain ⟨n,b,row,_,res⟩ := observe h sig ok; rw [eq] at row
  obtain ⟨e,fr,a,hold,keep,sc⟩ := row
  exact ⟨fr,e.trans sig,h.paid,n,a,sc,hold,fun k => res (keep k)⟩

theorem send (ne : i ≠ j) (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store)
    (eq : bstep c st = .send p z st') : (p = i ∨ p = j) ∧ z.store = c.store ∧ z.sig = Function.update s p (s p + 1) ∧
      Cell i j R relay q r (Function.update s p (s p + 1)) z.store st' := by
  obtain ⟨n,b,row,hold,res⟩ := observe h sig ok; rw [eq] at row
  obtain ⟨store,e,left|right⟩ := row
  · obtain ⟨rfl,pay,sc⟩ := left
    exact ⟨Or.inl rfl,store,by rw [e,sig],by simpa [ne.symm] using pay,n,b,by simpa [ne.symm] using sc,by rw [store]; exact hold,res⟩
  · obtain ⟨rfl,pay,sc⟩ := right
    exact ⟨Or.inr rfl,store,by rw [e,sig],by simpa [ne] using pay,n,b,by simpa [ne] using sc,by rw [store]; exact hold,res⟩

private theorem more {k l k' l' u v} (b : Paid R k l u v) (ik : k ≤ k') (jl : l ≤ l') : Paid R k' l' u v := by
  intro co; obtain ⟨a,c,e,f⟩ := b co; refine ⟨a,c,?_,?_⟩
  · intro hu; specialize e hu; split at e <;> split <;> first | contradiction | omega
  · intro hv nr; specialize f hv nr; split at f <;> split <;> first | contradiction | omega

theorem test {g f} (ne : i ≠ j) (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store)
    (eq : bstep c st = .block g f) (mem : p ∈ g.ports) (pos : 0 < q p) :
    (p = i ∨ p = j) ∧ (f p).1.store = c.store ∧ (f p).1.sig = s ∧
      Cell i j R relay (if g.take then Function.update q p (q p-1) else q)
        (if g.take then Function.update r p (r p+1) else r) s (f p).1.store (f p).2 := by
  obtain ⟨n,b,row,hold,_⟩ := observe h sig ok; rw [eq] at row
  obtain ⟨_,ports,_,_,l,rgt⟩ := row
  have mono (x) : r x ≤ (if g.take then Function.update r p (r p+1) else r) x := by
    cases g.take <;> simp [Function.update]; split <;> simp_all
  rcases ports _ mem with rfl|rfl
  · obtain ⟨_,store,e,sc⟩ := l ⟨ok.left pos,Or.inr mem⟩
    refine ⟨Or.inl rfl,store,e.trans sig,more h.paid (mono _) (mono _),n,{b with peek := !g.take},?_,?_,?_⟩
    · cases ht : g.take <;> simp [ht,ne.symm] at sc ⊢ <;> exact sc
    · rw [store]; exact hold
    · cases g.take <;> simp <;> omega
  · obtain ⟨_,store,e,sc⟩ := rgt ⟨ok.right pos,Or.inr mem⟩
    refine ⟨Or.inr rfl,store,e.trans sig,more h.paid (mono _) (mono _),n,{b with peek := !g.take},?_,?_,?_⟩
    · cases ht : g.take <;> simp [ht,ne] at sc ⊢ <;> exact sc
    · rw [store]; exact hold
    · cases g.take <;> simp <;> omega

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame
variable {d : ℕ} {i j : Fin d} {R : Role} {relay : Bool} {q r s : Fin d → ℕ}
    {st : St d} {c : Env d}

structure Closed (R : Role) (k l u v a b : ℕ) : Prop where
  root : R = .root → 2 < v
  left : R ≠ .outside → R ≠ .reflector → 2 < a+k → 2 < v
  right : R ≠ .outside → R ≠ .reflector → 0 < b+l → 0 < u
  front : R = .reflector → 2 < a+k → 0 < u
  back : R = .reflector → 0 < b+l → 2 < v
  consumed : R ≠ .outside → 2 < a+k → 0 < b+l → k = 3 ∧ l = 1

private theorem closed {k l u v} (done : Goal R k l u v) (a b : ℕ) : Closed R k l u v a b := by
  cases R <;> simp [Goal] at done <;> constructor <;> intros <;> first | contradiction | omega

private theorem waitClosed {k l u v} (wait : Wait R k l u v) (a b : ℕ)
    (empty : R ≠ .outside → a = 0 ∧ b = 0) (cap : R ≠ .outside → k ≤ 3 ∧ l ≤ 1) : Closed R k l u v a b := by
  have next := wait.2
  constructor
  · rintro rfl; exact (next (by decide)).1 rfl
  · intro co ne full; rw [(empty co).1,zero_add] at full; exact (next co).2.2.1 full ne
  · intro co ne full; rw [(empty co).2,zero_add] at full; exact (next co).2.1 full ne
  · rintro rfl hit; have co : Role.reflector ≠ .outside := by decide
    rw [(empty co).1,zero_add] at hit; exact ((next co).2.2.2 rfl).1 hit
  · rintro rfl hit; have co : Role.reflector ≠ .outside := by decide
    rw [(empty co).2,zero_add] at hit; exact ((next co).2.2.2 rfl).2 hit
  · intro co; obtain ⟨ea,eb⟩ := empty co; obtain ⟨ka,lb⟩ := cap co; omega

theorem idle (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store)
    (cap : R ≠ .outside → r i ≤ 3 ∧ r j ≤ 1)
    (off : bstep c st = .finished ∨ ∃ g f, bstep c st = .block g f ∧ ∀ p ∈ g.ports, q p < max g.need 1) :
    Closed R (r i) (r j) (s i) (s j) (q i) (q j) ∧
    (relay = true → R ≠ .outside → 2 ≤ r i → c.store.qcls i = .nonCounting ∧ c.store.qcls j = .nonCounting) ∧
    (Goal R (r i) (r j) (s i) (s j) → bstep c st = .finished) := by
  obtain ⟨n,b,row,store,_⟩ := observe h sig ok
  have cls (co : R ≠ .outside) (e : b.cls = true) : c.store.qcls i = .nonCounting ∧ c.store.qcls j = .nonCounting := by
    have v := store.2.1 e; cases R <;> first | contradiction | exact v
  rcases off with e|⟨g,f,e,absent⟩
  · rw [e] at row; exact ⟨closed row.1 _ _,fun rel co _ => cls co (row.2.2 rel),fun _ => e⟩
  · rw [e] at row; obtain ⟨need,_,wait,cl,l,r⟩ := row
    refine ⟨waitClosed wait _ _ ?_ cap,fun rel co k => cls co (cl rel co k),fun v => (wait.1 v).elim⟩
    intro co; rw [need] at absent
    constructor
    · by_contra! pos; have := absent i (l ⟨ok.left (by omega),Or.inl co⟩).1; omega
    · by_contra! pos; have := absent j (r ⟨ok.right (by omega),Or.inl co⟩).1; omega

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ChunkParallel
variable {d : ℕ}
abbrev Pair (d : ℕ) := Fin d × Fin d
structure Plan (d : ℕ) where
  pairs : Pairs d
  relay : Bool
  incoming : Pair d → Fin d
  outgoing : Pair d → Fin d
  role : Pair d → Role
  perm : IsPairing pairs
  sides : ∀ a ∈ pairs, a = (incoming a,outgoing a) ∨ a = (outgoing a,incoming a)
  diff : ∀ a ∈ pairs, incoming a ≠ outgoing a

variable {L : Plan d} {q r s : Fin d → ℕ} {c z : Env d} {bs : List (St d)} {n : ℕ}

structure Group (L : Plan d) (q r s : Fin d → ℕ) (c : Env d) (bs : List (St d)) : Prop where
  sig : c.sig = s
  pi : c.store.pi = L.pairs
  len : bs.length = L.pairs.length
  rows : ∀ (n : ℕ) a, L.pairs[n]? = some a → ∃ u, bs[n]? = some u ∧
    Cell (L.incoming a) (L.outgoing a) (L.role a) L.relay q r s c.store u

theorem atPick {u : St d} (h : Group L q r s c bs) (sel : bs[n]? = some u) :
    ∃ a, L.pairs[n]? = some a ∧ Cell (L.incoming a) (L.outgoing a) (L.role a) L.relay q r s c.store u := by
  have small : n < L.pairs.length := h.len ▸ (List.getElem?_eq_some_iff.mp sel).choose
  have e := List.getElem?_eq_getElem small
  obtain ⟨v,eq,row⟩ := h.rows _ _ e; rw [sel] at eq; cases eq; exact ⟨_,e,row⟩

private theorem separate {k : ℕ} {a b : Pair d} (ha : L.pairs[n]? = some a) (hb : L.pairs[k]? = some b) (ne : k ≠ n) :
    L.incoming b ≠ L.incoming a ∧ L.incoming b ≠ L.outgoing a ∧
    L.outgoing b ≠ L.incoming a ∧ L.outgoing b ≠ L.outgoing a := by
  have aa := L.sides a (List.mem_of_getElem? ha); have bb := L.sides b (List.mem_of_getElem? hb)
  obtain ⟨u,v⟩ := b
  have eq := PairFocus.separated (L.perm.nodup_iff.mpr (List.nodup_finRange _)) hb ha ne.symm
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at eq
  grind

theorem give {q' : Fin d → ℕ} (h : Group L q r s c bs) (mono : ∀ i, q i ≤ q' i) : Group L q' r s c bs := by
  refine ⟨h.sig,h.pi,h.len,?_⟩; intro k b hb
  obtain ⟨u,e,row⟩ := h.rows k b hb
  exact ⟨u,e,move row (mono _) (mono _) rfl rfl rfl rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩⟩

private theorem changeOne {a : Pair d} {v : St d} {q' r' s' : Fin d → ℕ} (h : Group L q r s c bs)
    (ha : L.pairs[n]? = some a) (fr : Unchanged (L.role a) (L.incoming a) (L.outgoing a) c.store z.store) (sig : z.sig = s')
    (away : ∀ p, p ≠ L.incoming a → p ≠ L.outgoing a → q p ≤ q' p ∧ r' p = r p ∧ s' p = s p)
    (here : Cell (L.incoming a) (L.outgoing a) (L.role a) L.relay q' r' s' z.store v) :
    Group L q' r' s' z (bs.set n v) := by
  refine ⟨sig,fr.1.trans h.pi,by simp [h.len],?_⟩; intro k b hb
  obtain ⟨u,sel,row⟩ := h.rows k b hb
  by_cases e : k = n
  · subst k; rw [ha] at hb; cases hb
    exact ⟨v,by simp [(List.getElem?_eq_some_iff.mp sel).choose],here⟩
  · obtain ⟨ii,ij,ji,jj⟩ := separate ha hb e
    obtain ⟨qi,ri,si⟩ := away _ ii ij
    exact ⟨u,by simpa [List.getElem?_set,e,Ne.symm e] using sel,move row qi (away _ ji jj).1 ri (away _ ji jj).2.1 si (away _ ji jj).2.2 (fr.2.2.2 _ ii ij) (fr.2.2.2 _ ji jj)⟩

def FrameOK (L : Plan d) (v w : Store d) := w.result = v.result ∧
  ((∀ a ∈ L.pairs, L.role a ≠ .outside) → ∀ p, v.qcls p = .nonCounting → w.qcls p = .nonCounting)

theorem reflFrame (L : Plan d) (v : Store d) : FrameOK L v v := ⟨rfl,fun _ _ => id⟩

abbrev Pass (L : Plan d) (q r s : Fin d → ℕ) (v : Store d) :=
  ∀ a ∈ L.pairs, Permit (L.incoming a) (L.outgoing a) (L.role a) L.relay q r s v

theorem updateTau {v : St d} (h : Group L q r s c bs) (pass : Pass L q r s c.store) (pick : Pick c bs n (.tau z v)) :
    FrameOK L c.store z.store ∧ Group L q r s z (bs.set n v) := by
  obtain ⟨u,sel,eq⟩ := pick; obtain ⟨a,ha,row⟩ := atPick h sel
  have mem := List.mem_of_getElem? ha
  obtain ⟨fr,sig,next⟩ := tau row h.sig (pass a mem) eq
  refine ⟨⟨fr.2.1,?_⟩,changeOne h ha fr sig (fun _ _ _ => ⟨le_rfl,rfl,rfl⟩) next⟩
  intro core p prev; rcases fr.2.2.1 p with e|e
  · exact e.trans prev
  · have co := core a mem; rw [e]; cases h : L.role a <;> first | rfl | contradiction

theorem updateSend {v : St d} {p} (h : Group L q r s c bs) (pass : Pass L q r s c.store) (pick : Pick c bs n (.send p z v)) :
    FrameOK L c.store z.store ∧ Group L q r (Function.update s p (s p+1)) z (bs.set n v) := by
  obtain ⟨u,sel,eq⟩ := pick; obtain ⟨a,ha,row⟩ := atPick h sel
  have mem := List.mem_of_getElem? ha
  obtain ⟨side,store,sig,next⟩ := send (L.diff a mem) row h.sig (pass a mem) eq
  refine ⟨by rw [store]; exact reflFrame _ _,changeOne h ha (by rw [store]; exact same _ _ _) sig ?_ next⟩
  intro x ni nj; have ne : x ≠ p := by rcases side with rfl|rfl <;> assumption
  exact ⟨le_rfl,rfl,Function.update_of_ne ne _ _⟩

theorem updateTest {g f p} (h : Group L q r s c bs) (pass : Pass L q r s c.store)
    (pick : Pick c bs n (.block g f)) (mem : p ∈ g.ports) (pos : 0 < q p) :
    FrameOK L c.store (f p).1.store ∧ Group L (if g.take then Function.update q p (q p-1) else q)
      (if g.take then Function.update r p (r p+1) else r) s (f p).1 (bs.set n (f p).2) := by
  obtain ⟨u,sel,eq⟩ := pick; obtain ⟨a,ha,row⟩ := atPick h sel
  have ha' := List.mem_of_getElem? ha
  obtain ⟨side,store,sig,next⟩ := test (L.diff a ha') row h.sig (pass a ha') eq mem pos
  refine ⟨by rw [store]; exact reflFrame _ _,changeOne h ha (by rw [store]; exact same _ _ _) sig ?_ next⟩
  intro x ni nj; have ne : x ≠ p := by rcases side with rfl|rfl <;> assumption
  cases g.take <;> simp [ne]

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d}

abbrev Machine (code : Code d (Store d)) (x : ChunkIO d) := code.prog (Store.fresh x) PairParallel.Out
variable {c z : LConfig (Machine code x)} {ctx : Env d} {bs : List (St d)} {main : St d}

def Counts (L : Plan d) (s r : Fin d → ℕ) := ∀ a ∈ L.pairs,
  Goal (L.role a) (r (L.incoming a)) (r (L.outgoing a)) (s (L.incoming a)) (s (L.outgoing a))

def Signed (L : Plan d) (ctx : Env d) := ctx.store.pi = L.pairs ∧ ∀ a ∈ L.pairs,
  ctx.store.qout a.1 = some (.one (L.role a).bit) ∧ (L.relay = true → ctx.store.qcls a.1 = (L.role a).cls)

theorem join (h : Group L c.queue c.consumed c.sent ctx bs) (pass : Pass L c.queue c.consumed c.sent ctx.store)
    (empty : ∀ u ∈ bs, u = []) : Counts L c.sent c.consumed ∧ Signed L ctx := by
  have done (a) (ha : a ∈ L.pairs) :
      Goal (L.role a) (c.consumed (L.incoming a)) (c.consumed (L.outgoing a)) (c.sent (L.incoming a)) (c.sent (L.outgoing a)) ∧
      ctx.store.qout a.1 = some (.one (L.role a).bit) ∧ (L.relay = true → ctx.store.qcls a.1 = (L.role a).cls) := by
    obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨u,sel,row⟩ := h.rows n a (by simp [lt,eq]); obtain rfl := empty u (List.mem_of_getElem? sel)
    obtain ⟨_,_,rule,store,_⟩ := observe row h.sig (pass a ha)
    change Goal _ _ _ _ _ ∧ _ at rule
    obtain ⟨goal,post,cls⟩ := rule
    obtain ⟨oi,oj⟩ := store.2.2 post
    rcases L.sides a ha with e|e
    · have p := congrArg Prod.fst e; change a.1 = L.incoming a at p
      exact ⟨goal,by rw [p]; exact oi,fun r => by rw [p]; exact (store.2.1 (cls r)).1⟩
    · have p := congrArg Prod.fst e; change a.1 = L.outgoing a at p
      exact ⟨goal,by rw [p]; exact oj,fun r => by rw [p]; exact (store.2.1 (cls r)).2⟩
  exact ⟨fun a ha => (done a ha).1,h.pi,fun a ha => (done a ha).2⟩

theorem advance {N} (hs : c.status = .running ⟨ctx,main,some bs⟩)
    (h : Group L c.queue c.consumed c.sent ctx bs) (pass : Pass L c.queue c.consumed c.sent ctx.store)
    (cap : Capacity bs N) (op : c.opStep = some z) :
    (z.status = .running ⟨ctx,main,none⟩ ∧ Counts L z.sent z.consumed ∧ Signed L ctx) ∨
    ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ FrameOK L ctx.store ctx'.store ∧
      Group L z.queue z.consumed z.sent ctx' bs' ∧ Capacity bs' M := by
  let st : (Machine code x).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs PairParallel.Out ((Machine code x).step st) := dispatch ..
  have next := BranchProgress.advance (code := code) (s₀ := Store.fresh x) (out := PairParallel.Out) cap hs op
  simp only [LConfig.opStep,hs] at op; generalize hi : (Machine code x).step st = instr at ins op
  cases ins with
  | join empty => cases Option.some.inj op; exact Or.inl ⟨rfl,join h pass empty⟩
  | halt _ _ => cases Option.some.inj op; rcases next with h|⟨_,_,_,_,h,_⟩ <;> cases h
  | tau a w t pick =>
    obtain ⟨m,lt,cap'⟩ := tauLess cap pick; obtain ⟨fr,y⟩ := updateTau h pass pick
    cases Option.some.inj op; exact Or.inr ⟨m,lt,w,_,rfl,fr,y,cap'⟩
  | send a p w t pick =>
    obtain ⟨m,lt,cap'⟩ := sendLess cap pick; obtain ⟨fr,y⟩ := updateSend h pass pick
    cases Option.some.inj op; exact Or.inr ⟨m,lt,w,_,rfl,fr,y,cap'⟩
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨u,g,p⟩ := triple; obtain ⟨mem,a,f,pick,hsc⟩ := win _ _ _ _ hf
      obtain ⟨m,lt,cap'⟩ := testLess cap pick mem
      obtain ⟨fr,y⟩ := updateTest h pass pick mem (PairParallel.positive hf)
      cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;> right <;> refine ⟨m,lt,_,_,rfl,fr,?_,cap'⟩ <;>
        simpa [ht] using y

def Caps (L : Plan d) (r : Fin d → ℕ) := ∀ a ∈ L.pairs, L.role a ≠ .outside →
  r (L.incoming a) ≤ 3 ∧ r (L.outgoing a) ≤ 1

def Settled (L : Plan d) (q r s : Fin d → ℕ) := ∀ a ∈ L.pairs,
  Closed (L.role a) (r (L.incoming a)) (r (L.outgoing a)) (s (L.incoming a)) (s (L.outgoing a))
    (q (L.incoming a)) (q (L.outgoing a))

def Plain (L : Plan d) := ∀ a ∈ L.pairs, L.role a ≠ .outside

theorem stopped (hs : c.status = .running ⟨ctx,main,some bs⟩)
    (h : Group L c.queue c.consumed c.sent ctx bs) (pass : Pass L c.queue c.consumed c.sent ctx.store)
    (cap : Caps L c.consumed) (off : c.enabled = false) :
    Settled L c.queue c.consumed c.sent ∧
    (L.relay = true → Plain L → (∀ a ∈ L.pairs, 2 ≤ c.consumed (L.incoming a)) → ∀ p, ctx.store.qcls p = .nonCounting) ∧
    ¬ Counts L c.sent c.consumed := by
  simp only [LConfig.enabled,hs] at off
  cases ins : (Machine code x).step ⟨ctx,main,some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step PairParallel.Out ⟨ctx,main,some bs⟩ = .test gs fl sc at ins
  have rows (a) (ha : a ∈ L.pairs) :
      Closed (L.role a) (c.consumed (L.incoming a)) (c.consumed (L.outgoing a)) (c.sent (L.incoming a)) (c.sent (L.outgoing a))
        (c.queue (L.incoming a)) (c.queue (L.outgoing a)) ∧
      (L.relay = true → L.role a ≠ .outside → 2 ≤ c.consumed (L.incoming a) →
        ctx.store.qcls (L.incoming a) = .nonCounting ∧ ctx.store.qcls (L.outgoing a) = .nonCounting) := by
    obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨u,sel,row⟩ := h.rows n a (by simp [lt,eq])
    have blocked : bstep ctx u = .finished ∨ ∃ g f, bstep ctx u = .block g f ∧ ∀ p ∈ g.ports, c.queue p < max g.need 1 := by
      by_cases done : bstep ctx u = .finished
      · exact Or.inl done
      obtain ⟨g,f,eq,hg⟩ := testCovers ins (show Pick ctx bs n (bstep ctx u) from ⟨u,sel,rfl⟩) done
      right; refine ⟨g,f,eq,?_⟩; intro p mem; by_contra! full
      have hit := readyGuard g hg c.queue p mem full 0
      cases he : fireFrom c.queue gs 0 with
      | none => contradiction
      | some _ => simp [he] at off
    obtain ⟨st,cls,_⟩ := idle row h.sig (pass a ha) (cap a ha) blocked
    exact ⟨st,cls⟩
  refine ⟨fun a ha => (rows a ha).1,?_,?_⟩
  · intro rel plain all p
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp (L.perm.mem_iff.mpr (List.mem_finRange p))
    obtain ⟨left,right⟩ := (rows a ha).2 rel (plain a ha) (all a ha)
    have sides := L.sides a ha; simp at hp; grind
  · intro full
    obtain ⟨g,_,a,f,u,sel,eq⟩ := waiting ctx main bs PairParallel.Out ins
    obtain ⟨b,hb,row⟩ := atPick h sel
    have mem := List.mem_of_getElem? hb
    obtain ⟨_,_,r,_⟩ := observe row h.sig (pass b mem); rw [eq] at r
    exact r.2.2.1.1 (full b mem)

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d}

abbrev Text (d : ℕ) := Code d (Store d)
abbrev State (d : ℕ) := RunState d (Store d)

def spliceAt (L : Plan d) : Pairs d :=
  match L.pairs.find? (fun a => (L.role a).bit), L.pairs.find? (fun a => decide ((L.role a).cls = .counting)) with
  | some w, some cp => splice L.pairs w cp
  | _, _ => L.pairs

def output (L : Plan d) : ChunkIO d := (.none,if L.relay then spliceAt L else L.pairs)

private def checkLast : Text d := .get fun c => if c.store.cgl then .set (fun s => {s with result := .leader}) .halt else .done
private def relayLast : Text d := .get fun c => if c.store.term then .set (fun s => {s with result := .nonLeader}) .halt else .done
private def exitCode (relay : Bool) : Text d := if relay then .set afterRelay relayLast
  else .set (fun s => {s with cgl := allZero s}) checkLast

private theorem agree {α : Type} {f g : α → Bool} (as : List α) (e : ∀ a ∈ as, f a = g a) : as.find? f = as.find? g := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.find?_cons,e a List.mem_cons_self,ih (fun z h => e z (List.mem_cons_of_mem _ h))]

private theorem noZero {ctx : Env d} (sign : Signed L ctx) (nonempty : L.pairs ≠ []) : allZero ctx.store = false := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ nonempty
  apply Bool.eq_false_iff.mpr; intro all
  have yes := List.all_eq_true.mp all a (by rw [sign.1]; exact ha)
  simp [(sign.2 a ha).1] at yes

private theorem relayResult {ctx : Env d} (sign : Signed L ctx) (rel : L.relay = true) (ne : L.pairs ≠ []) :
    afterRelay ctx.store = {ctx.store with pi := spliceAt L, term := false} := by
  have wit : L.pairs.find? (fun a => decide (ctx.store.qout a.1 = some (.one true))) = L.pairs.find? (fun a => (L.role a).bit) := by
    apply agree; intro a ha; simp [(sign.2 a ha).1]
  have count : L.pairs.find? (fun a => decide (ctx.store.qcls a.1 = .counting)) =
      L.pairs.find? (fun a => decide ((L.role a).cls = .counting)) := by
    apply agree; intro a ha; simp [(sign.2 a ha).2 rel]
  unfold afterRelay spliceAt; rw [noZero sign ne,sign.1,wit,count]
  split <;> simp [sign.1] <;> grind

inductive Tail (L : Plan d) : State d → ℕ → Prop where
  | empty (ctx : Env d) (ok : PairParallel.Out ctx = output L) : Tail L ⟨ctx,[],none⟩ 1
  | tau {st z n} (op : RunState.step PairParallel.Out st = .tau z) (next : Tail L z n) : Tail L st (n+1)

private theorem tail {ctx : Env d} (sign : Signed L ctx) (fresh : ctx.store.result = .none) (ne : L.pairs ≠ []) :
    Tail L ⟨ctx,[.code (exitCode L.relay)],none⟩ 4 := by
  cases eq : L.relay with
  | false =>
    let w : Env d := {ctx with store := {ctx.store with cgl := false}}
    refine .tau (z := ⟨w,[.code checkLast],none⟩) ?_ (.tau (z := ⟨w,[.code .done],none⟩) rfl
      (.tau (z := ⟨w,[],none⟩) rfl (.empty _ ?_)))
    · simp [RunState.step,bstep,exitCode,w,noZero sign ne]
    · simp [PairParallel.Out,w,output,eq,fresh,sign.1]
  | true =>
    let w : Env d := {ctx with store := {ctx.store with pi := spliceAt L, term := false}}
    refine .tau (z := ⟨w,[.code relayLast],none⟩) ?_ (.tau (z := ⟨w,[.code .done],none⟩) rfl
      (.tau (z := ⟨w,[],none⟩) rfl (.empty _ ?_)))
    · simp [RunState.step,bstep,exitCode,w,relayResult sign eq ne]
    · simp [PairParallel.Out,w,output,eq,fresh]

def Debt (L : Plan d) (s r : Fin d → ℕ) := ∀ a ∈ L.pairs,
  Paid (L.role a) (r (L.incoming a)) (r (L.outgoing a)) (s (L.incoming a)) (s (L.outgoing a))

def Clear (L : Plan d) (ctx : Env d) := L.relay = true → Plain L → ∀ p, ctx.store.qcls p = .nonCounting

def Early (L : Plan d) (sealed : Bool) := sealed = true → L.relay = true → ¬ Plain L

inductive Start (L : Plan d) (s r : Fin d → ℕ) : State d → ℕ → Prop where
  | fork {st} (ctx : Env d) (bs : List (St d)) {n} (cap : Capacity bs n)
      (op : RunState.step PairParallel.Out st = .tau ⟨ctx,[.code (exitCode L.relay)],some bs⟩)
      (fresh : ctx.store.result = .none) (start : ∀ q, Group L q r s ctx bs) : Start L s r st (n+6)
  | tau {st z n} (op : RunState.step PairParallel.Out st = .tau z) (next : Start L s r z n) : Start L s r st (n+1)

inductive Stage (L : Plan d) (sealed : Bool) (c : LConfig (Machine code x)) : ℕ → Prop where
  | asleep {n} (hs : c.status = .asleep) (no : Early L sealed) (zero : ∀ i, c.consumed i = 0) (debt : Debt L c.sent c.consumed)
      (start : Start L c.sent c.consumed (Machine code x).init n) : Stage L sealed c 0
  | pre {st n} (hs : c.status = .running st) (debt : Debt L c.sent c.consumed)
      (no : Early L sealed) (start : Start L c.sent c.consumed st n) : Stage L sealed c n
  | par {ctx bs n} (hs : c.status = .running ⟨ctx,[.code (exitCode L.relay)],some bs⟩)
      (h : Group L c.queue c.consumed c.sent ctx bs) (ok : sealed = true → Clear L ctx)
      (fresh : ctx.store.result = .none) (cap : Capacity bs n) : Stage L sealed c (n+5)
  | exit {st n} (hs : c.status = .running st) (cnt : Counts L c.sent c.consumed) (tail : Tail L st n) : Stage L sealed c n
  | done (hs : c.status = .completed (output L)) (cnt : Counts L c.sent c.consumed) : Stage L sealed c 0

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d}
    {c z : LConfig (Machine code x)} {N : ℕ} {sealed : Bool}

structure Safe (L : Plan d) (sealed : Bool) (c : LConfig (Machine code x)) : Prop where
  nonempty : L.pairs ≠ []
  forward : ∀ a ∈ L.pairs, L.role a = .forward → Plain L
  witness : ∀ a ∈ L.pairs, L.role a = .reflector → ¬ Plain L
  cap : Caps L c.consumed
  pre : sealed = false → ∀ a ∈ L.pairs, L.role a ≠ .outside →
    c.queue (L.incoming a) + c.queue (L.outgoing a) + c.consumed (L.incoming a) ≤ 2
  i : ∀ a ∈ L.pairs, 0 < c.queue (L.incoming a) → MayI (L.role a) (c.consumed (L.incoming a)) (c.sent (L.incoming a))
  j : ∀ a ∈ L.pairs, 0 < c.queue (L.outgoing a) → MayJ (L.role a) (c.consumed (L.outgoing a)) (c.sent (L.incoming a)) (c.sent (L.outgoing a))

private theorem permits {ctx bs} (safe : Safe L sealed c) (g : Group L c.queue c.consumed c.sent ctx bs)
    (ok : sealed = true → Clear L ctx) : Pass L c.queue c.consumed c.sent ctx.store := by
  intro a ha; refine ⟨safe.i a ha,safe.j a ha,?_⟩; intro relay pos high
  have ready (co : L.role a ≠ .outside) : sealed = true := by
    cases e : sealed
    · have := safe.pre e a ha co; omega
    · rfl
  constructor
  · intro e; have clear := ok (ready (by simp [e])) relay (safe.forward a ha e)
    apply List.any_eq_false.mpr; intro b _; simp [clear]
  · intro e; have mixed := safe.witness a ha e
    unfold Plain at mixed; push Not at mixed
    obtain ⟨b,hb,rb⟩ := mixed; obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨u,_,row⟩ := g.rows n b (by simp [lt,eq])
    obtain ⟨_,_,_,store,_⟩ := row.line
    obtain ⟨i,j⟩ := store.1 rb
    apply List.any_eq_true.mpr; refine ⟨b,by rwa [g.pi],decide_eq_true ?_⟩
    have side := L.sides b hb; grind

theorem step (h : Stage L sealed c N) (safe : Safe L sealed c) (op : c.opStep = some z) :
    ∃ M < N, Stage L sealed z M := by
  cases h with
  | asleep hs _ _ _ _ | done hs _ => simp [LConfig.opStep,hs] at op
  | pre hs debt no start =>
    rw [LConfig.opStep,hs] at op
    cases start with
    | tau ins next =>
      simp only [Machine,Code.prog,ins] at op; cases Option.some.inj op
      exact ⟨_,Nat.lt_succ_self _,.pre rfl debt no next⟩
    | fork ctx bs cap ins fresh group =>
      simp only [Machine,Code.prog,ins] at op; cases Option.some.inj op
      exact ⟨_,Nat.lt_succ_self _,.par rfl (group _) (fun e r p => (no e r p).elim) fresh cap⟩
  | par hs g ok fresh cap =>
    rcases advance hs g (permits safe g ok) cap op with ⟨eq,cnt,sign⟩ | ⟨m,lt,w,b,eq,fr,g',cap'⟩
    · exact ⟨4,by omega,.exit eq cnt (tail sign fresh safe.nonempty)⟩
    · exact ⟨m+5,by omega,.par eq g' (fun e r p i => fr.2 p i (ok e r p i)) (fr.1.trans fresh) cap'⟩
  | exit hs cnt last =>
    rw [LConfig.opStep,hs] at op
    cases last with
    | tau ins next =>
      simp only [Machine,Code.prog,ins] at op; cases Option.some.inj op
      exact ⟨_,Nat.lt_succ_self _,.exit rfl cnt next⟩
    | empty ctx ans =>
      change some _ = some z at op; cases Option.some.inj op
      exact ⟨0,by decide,.done (by simp [Machine,Code.prog,RunState.step,bstep,ans]) cnt⟩

theorem stable (h : Stage L sealed c N) (safe : Safe L sealed c) (op : LStep _ c z) : ∃ M, Stage L sealed z M := by
  cases op with
  | op _ eq => obtain ⟨m,_,h⟩ := step h safe eq; exact ⟨m,h⟩
  | deliver p _ =>
    cases h with
    | asleep hs no zero debt st => exact ⟨_,.asleep hs no zero debt st⟩
    | pre hs debt no st => exact ⟨_,.pre hs debt no st⟩
    | par hs g ok fresh cap =>
      refine ⟨_,.par hs (give g ?_) ok fresh cap⟩
      intro i; change c.queue i ≤ Function.update c.queue p (c.queue p + 1) i
      by_cases e : i = p <;> simp [e]
    | exit hs cnt tail => exact ⟨_,.exit hs cnt tail⟩
    | done hs cnt => exact ⟨_,.done hs cnt⟩
  | wake hw =>
    cases h with
    | asleep _ no _ debt st => exact ⟨_,.pre rfl debt no st⟩
    | _ => simp_all

theorem debt (h : Stage L sealed c N) : Debt L c.sent c.consumed := by
  cases h with
  | asleep _ _ _ b _ | pre _ b _ _ => exact b
  | par _ g _ _ _ =>
    intro a ha; obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨_,_,row⟩ := g.rows n a (by simp [lt,eq]); exact row.paid
  | exit _ cnt _ | done _ cnt =>
    intro a ha; have yes := cnt a ha; cases e : L.role a <;> simp [e,Goal,Paid] at yes ⊢ <;> omega

theorem initialOff (h : Stage L false c N) (small : Safe L false c) (off : c.enabled = false)
    (two : ∀ a ∈ L.pairs, L.role a ≠ .outside → 2 ≤ c.consumed (L.incoming a)) : Stage L true c N := by
  cases h with
  | asleep hs _ zero debt start =>
    refine .asleep hs ?_ zero debt start; intro _ _ plain
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ small.nonempty
    have := two a ha (plain a ha); rw [zero] at this; omega
  | pre hs _ _ start =>
    rw [LConfig.enabled,hs] at off
    cases start with
    | fork _ _ _ ins _ _ | tau ins _ => simp [Machine,Code.prog,ins] at off
  | par hs g ok fresh cap =>
    refine .par hs g ?_ fresh cap; intro _ rel plain
    exact (stopped hs g (permits small g ok) small.cap off).2.1 rel plain (fun a ha => two a ha (plain _ ha))
  | exit hs cnt tail => exact .exit hs cnt tail
  | done hs cnt => exact .done hs cnt

theorem quiet (h : Stage L true c N) (safe : Safe L true c) (awake : c.status ≠ .asleep) (off : c.enabled = false) :
    Settled L c.queue c.consumed c.sent ∧ (Counts L c.sent c.consumed → c.status = .completed (output L)) := by
  cases h with
  | asleep hs _ _ _ _ => contradiction
  | pre hs _ _ start =>
    rw [LConfig.enabled,hs] at off
    cases start with
    | fork _ _ _ ins _ _ | tau ins _ => simp [Machine,Code.prog,ins] at off
  | par hs g ok _ cap =>
    have out := stopped hs g (permits safe g ok) safe.cap off
    exact ⟨out.1,fun complete => (out.2.2 complete).elim⟩
  | exit hs _ last =>
    rw [LConfig.enabled,hs] at off
    cases last with
    | empty => contradiction
    | tau ins _ => simp [Machine,Code.prog,ins] at off
  | done hs cnt => exact ⟨fun a ha => closed (cnt a ha) _ _,fun _ => hs⟩

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ProbeClock BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d} {c : LConfig (Machine code x)}

structure RelaySetup (L : Plan d) (x : ChunkIO d) : Prop where
  same : L.pairs = x.2
  relay : L.relay = true
  nr : ∀ a ∈ L.pairs, L.role a ≠ .root
  ext : ∀ a ∈ L.pairs, L.role a = .outside → a = (L.outgoing a,L.incoming a)
  fresh : x.1 = .none

private theorem startRelay (setup : RelaySetup L x) :
    Start L (fun _ => 0) (fun _ => 0) (Machine (chunkCode d .relay) x).init (17 * L.pairs.length + 9) := by
  let z : Env d := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
  let b := L.pairs.map relayBranch
  let k : Text d := exitCode L.relay
  let get : Text d := .get fun c => .par (c.store.pi.map relayBranch) k
  refine .tau (z := ⟨z,[.code (.resetCounters get)],none⟩) ?_ (.tau (z := ⟨z,[.code get],none⟩) rfl
    (.tau (z := ⟨z,[.code (.par b k)],none⟩) ?_ (.fork z _ (initial L.pairs) rfl setup.fresh ?_)))
  · unfold get k; rw [setup.relay]; rfl
  · unfold b; rw [setup.same]; rfl
  · intro q; refine ⟨rfl,setup.same.symm,by simp,?_⟩; intro n a ha
    have mem := List.mem_of_getElem? ha
    refine ⟨[.code (relayBranch a)],by simp [ha],by simp [Paid],?_⟩
    rw [setup.relay]
    by_cases out : L.role a = .outside
    · refine ⟨15,bare false,?_,by simp [Mark.Stored,bare,z,Store.fresh],by simp [bare]⟩
      rw [out]; have e := setup.ext a mem out
      exact (congrArg (fun p => Script (L.incoming a) (L.outgoing a) .outside true 15 0 0 0 0 (bare false) [.code (relayBranch p)]) e).mpr (relayOutside (L.diff a mem))
    · have nr := setup.nr a mem
      have role : L.role a = .forward ∨ L.role a = .reflector ∨ L.role a = .backward := by cases e : L.role a <;> simp_all
      exact ⟨17,bare false,relayCore (L.diff a mem) (L.sides a mem) role,by simp [Mark.Stored,bare,out],by simp [bare]⟩

theorem sleep (setup : RelaySetup L x) : Stage L false (LConfig.init (Machine (chunkCode d .relay) x)) 0 :=
  .asleep rfl (by simp [Early]) (fun _ => rfl) (fun _ _ => by simp [Paid,LConfig.init]) (startRelay setup)

structure CheckSetup (L : Plan d) (z : Env d) (j : Fin d) : Prop where
  same : z.store.pi = L.pairs
  role : L.relay = false
  init : ∀ a ∈ L.pairs, L.role a = .root ↔ a.2 = j
  other : ∀ a ∈ L.pairs, L.role a = .root ∨ L.role a = .forward ∨ L.role a = .backward
  first : (lexMin z.store.pi).map Prod.snd = some j
  order : ∀ a ∈ L.pairs, a.1 = L.incoming a ∧ a.2 = L.outgoing a
  pair : ∀ a ∈ L.pairs, z.rho a.1 = 2 ∧ z.sig a.1 = 0 ∧ z.rho a.2 = 0 ∧ z.sig a.2 = 2
  fresh : z.store.result = .none

def checkCode (j : Fin d) (a : Pair d) : Text d :=
  .orCall (if some a.2 = some j then .initiator else .participant false) a.1 a.2 (PairScript.Finish a)

private theorem checkBound (j : Fin d) (a : Pair d) : Bounded 9 [.code (checkCode j a)] := by
  unfold checkCode; split
  · intro c; apply orBound a.1 a.2 _ _ 2 _ .i3; intro o x y z; rfl
  · intro c; apply orBound a.1 a.2 _ _ 2 _ (.p3 false); intro o x y z; rfl

theorem checkCapacity (j : Fin d) (as : Pairs d) :
    Capacity ((as.map (checkCode j)).map fun b => [.code b]) (9 * as.length) := by
  induction as with
  | nil => exact .nil
  | cons a as ih => simpa [Nat.mul_add,Nat.add_comm] using Capacity.cons (checkBound j a) ih

theorem check {z : Env d} {j : Fin d} (setup : CheckSetup L z j)
    (hs : c.status = .running ⟨z,[.code (globalCheck d)],none⟩) (s : c.sent = z.sig) (r : c.consumed = z.rho) :
    Stage L true c (9 * L.pairs.length + 7) := by
  refine .pre hs ?_ (by simp [Early,setup.role]) ?_
  · intro a ha; obtain ⟨hi,hj⟩ := setup.order a ha; obtain ⟨v,w,o,g⟩ := setup.pair a ha
    rw [s,r,←hi,←hj,w,g,v,o]; simp [Paid]
  · rw [s,r]
    let b := L.pairs.map (checkCode j)
    refine .tau (z := ⟨z,[.code (.par b (exitCode L.relay))],none⟩) ?_ (.fork z _ (checkCapacity j L.pairs) rfl setup.fresh ?_)
    · have eq := setup.first; rw [setup.same] at eq
      simp only [RunState.step,bstep,globalCheck,cglB,setup.same,eq,b,checkCode,PairScript.Finish,setup.role,exitCode,checkLast]
      rfl
    · intro q; refine ⟨rfl,setup.same,by simp,?_⟩; intro n a ha
      have mem := List.mem_of_getElem? ha
      obtain ⟨hi,hj⟩ := setup.order a mem; obtain ⟨v,w,o,g⟩ := setup.pair a mem
      have ne := L.diff a mem; rw [←hi,←hj] at ne
      refine ⟨[.code (checkCode j a)],by simp [ha],?_,?_⟩
      · rw [←hi,←hj,g,v,w,o]; simp [Paid]
      · rw [←hi,←hj,g,v,w,o,setup.role]; have root := setup.init a mem
        rcases setup.other a mem with e|e|e
        · refine ⟨10,bare false,?_,by simp [Mark.Stored,bare,e],by simp [bare]⟩
          rw [e]; simp only [checkCode,Option.some.injEq,if_pos (root.mp e)]; exact initiate a.1 a.2 ne.symm
        all_goals
          have diff : a.2 ≠ j := by intro p; have := root.mpr p; rw [e] at this; contradiction
          refine ⟨9,bare false,?_,by simp [Mark.Stored,bare,e],by simp [bare]⟩
          simp only [checkCode,Option.some.injEq,if_neg diff]
          exact participant ne (Or.inl rfl) (by simp [e])

end EulerianLE.WaveRules

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}

def label (k i : ℕ) : WaveRules.Role :=
  if i = 0 then .root else if i < k then .forward else if i = k then .reflector else .backward

theorem labels {k i} (pos : 0 < k) :
    label k i ≠ .outside ∧ (label k i = .root ↔ i = 0) ∧ (label k i = .forward ↔ 0 < i ∧ i < k) ∧
    (label k i = .reflector ↔ i = k) ∧ (label k i = .backward ↔ k < i) := by
  unfold label; split_ifs <;> simp <;> omega

structure Layout (w : Walk ρ ℓ t c j) (v : G.V) (L : Plan (G.deg v)) : Prop where
  pairs : L.pairs = rep x ℓ c v
  role : L.relay = decide (v ≠ ℓ)
  order : v = ℓ → ∀ a ∈ L.pairs, a.1 = L.incoming a ∧ a.2 = L.outgoing a
  ext : ∀ b ∈ L.pairs, L.role b = .outside → b = (L.outgoing b,L.incoming b) ∧
    ¬ Core ids r x ℓ ⟨v,L.outgoing b⟩
  index : ∀ b ∈ L.pairs, L.role b ≠ .outside → ∃ i < w.n, w.p i = ⟨v,L.outgoing b⟩ ∧ L.role b = label w.k i

theorem layout (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (w : Walk ρ ℓ t c j) (v : G.V) :
    ∃ L, Layout w v L := by
  classical
  let M := rep x ℓ c v
  let cw (i : Fin (G.deg v)) := PortCW ρ ℓ t ⟨v,i⟩
  let i (b : Pair (G.deg v)) := if cw b.2 then b.1 else b.2
  let o (b : Pair (G.deg v)) := if cw b.2 then b.2 else b.1
  have hp := pairing ρ h a v
  have edge (b) (hb : b ∈ M) : partner (rep x ℓ c) ⟨v,b.1⟩ = ⟨v,b.2⟩ := by
    have eq := CheckCycles.lookup (hp.nodup_iff.mpr (List.nodup_finRange _)) (p := b.1) (q := b.2) (Or.inl hb)
    simp [partner,eq]
  have classify (b : Pair (G.deg v)) : ∃ R : WaveRules.Role, b ∈ M →
      (R = .outside → b = (o b,i b) ∧ ¬ Core ids r x ℓ ⟨v,o b⟩) ∧
      (R ≠ .outside → ∃ l < w.n, w.p l = ⟨v,o b⟩ ∧ R = label w.k l) := by
    by_cases e : cw (o b)
    · obtain ⟨l,lt,eq⟩ := w.span _ e
      exact ⟨_,fun _ => ⟨fun no => ((labels (i := l) w.pos).1 no).elim,fun _ => ⟨l,lt,eq,rfl⟩⟩⟩
    refine ⟨.outside,fun hb => ⟨fun _ => ?_,by simp⟩⟩
    have ne : ¬ cw b.2 := fun y => e (by simpa [o,y] using y)
    simp only [o,i,if_neg ne,Prod.mk.eta,true_and]
    intro core; have cc := (colors ρ h a _ core).2
    have co := (partner_iff ρ h a _).mpr core
    rw [edge b hb] at cc co
    exact ne ⟨co,cc.mpr (fun f => e (by simpa [o,ne] using (show cw b.1 from ⟨core,f⟩)))⟩
  choose R rule using classify
  let L : Plan (G.deg v) := ⟨M,decide (v ≠ ℓ),i,o,R,hp,fun b _ => by unfold i o; split <;> simp,by
    intro b hb
    have ne := (TrailMate.mate (pairing ρ h a) ⟨v,b.1⟩).1
    rw [edge b hb] at ne
    unfold i o; split <;> intro eq <;> apply ne <;> simp [eq]⟩
  refine ⟨L,rfl,rfl,?_,fun b hb => (rule b hb).1,fun b hb => (rule b hb).2⟩
  intro ev b hb; subst v
  have mem : b ∈ c.store.pi := by change b ∈ rep x ℓ c ℓ at hb; simpa [rep] using hb
  have yes : cw b.2 := ⟨Or.inl rfl,(a.sent _).trans (a.circle.pair b mem).2.2.2⟩
  change b.1 = i b ∧ b.2 = o b; simp [i,o,yes]

theorem mates (e : Layout w v L) {b} (hb : b ∈ L.pairs) :
    partner (rep x ℓ c) ⟨v,L.outgoing b⟩ = ⟨v,L.incoming b⟩ := by
  have edge : CheckCycles.Edge L.pairs (L.outgoing b) (L.incoming b) := by
    rcases L.sides b hb with s|s
    · right; exact s ▸ hb
    · left; exact s ▸ hb
  have eq := CheckCycles.lookup (L.perm.nodup_iff.mpr (List.nodup_finRange _)) edge
  simp [partner,← e.pairs,eq]

theorem findPair (e : Layout w v L) (p : Fin (G.deg v)) :
    ∃ b ∈ L.pairs, p = L.incoming b ∨ p = L.outgoing b := by
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp (L.perm.mem_iff.mpr (List.mem_finRange p))
  refine ⟨b,hb,?_⟩; have := L.sides b hb; simp at hp; grind


theorem point (e : Layout w v L) {b} (hb : b ∈ L.pairs) :
    L.role b ≠ .outside ↔ Core ids r x ℓ ⟨v,L.outgoing b⟩ := by
  constructor
  · intro ne; obtain ⟨i,_,p,_⟩ := e.index b hb ne; rw [←p]; exact (w.cw i).1
  · exact fun co ne => (e.ext b hb ne).2 co

theorem pure (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (e : Layout w v L) :
    Plain L ↔ ¬ Border ids r x ℓ v := by
  constructor
  · rintro clean ⟨p,no⟩; obtain ⟨b,hb,eq⟩ := findPair e p
    have core := (point e hb).mp (clean b hb); apply no
    rcases eq with rfl|rfl
    · rw [←mates e hb]; exact (partner_iff ρ h a _).mpr core
    · exact core
  · exact fun clean b hb => (point e hb).mpr (by by_contra bad; exact clean ⟨_,bad⟩)

theorem row (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (e : Layout w v L) (i) (lt : i < w.n)
    (p : Fin (G.deg v)) (eq : w.p i = ⟨v,p⟩) : ∃ b ∈ L.pairs, p = L.outgoing b ∧ L.role b = label w.k i := by
  obtain ⟨b,hb,rfl|rfl⟩ := findPair e p
  · have co := (w.cw i).1; rw [eq,←mates e hb] at co
    obtain ⟨l,_,pl,_⟩ := e.index b hb ((point e hb).mpr ((partner_iff ρ h a _).mp co))
    have dir := w.cw l; rw [pl] at dir
    have cw := (w.cw i).2; rw [eq,←mates e hb] at cw
    exact ((colors ρ h a _ dir.1).2.mp cw dir.2).elim
  · obtain ⟨l,hl,pl,role⟩ := e.index b hb ((point e hb).mpr (eq ▸ (w.cw i).1))
    rw [w.unique l i hl lt (pl.trans eq.symm)] at role
    exact ⟨b,hb,rfl,role⟩

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}

section Node
variable (ρ)
abbrev node (v : G.V) (u : ℕ) (obs : Fin (G.deg v) → ℕ) :
    LConfig (Machine (chunkCode _ (chunkKind r (ids v))) (x v)) := view (ρ.cfg u) v obs

theorem enabled (v : G.V) (u : ℕ) (obs) : (node ρ v u obs).enabled = (ρ.cfg u).enabled v := by
  cases hs : (ρ.cfg u).status v with
  | asleep | completed => simp [node,Config.enabled,LConfig.enabled,view,hs]
  | running s =>
    change (view (ρ.cfg u) v obs).enabled = _
    cases hi : ((roundAlg G ids r).progs x v).step s <;> simp [Config.enabled,LConfig.enabled,view,hs,hi]


end Node

theorem wire (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (p : G.Port) (u) :
    D ρ p u ≤ S ρ (G.link p) u := Nat.le.intro (TrailWire.wire ρ p u)

def Allow (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (u : ℕ) (R : WaveRules.Role) (i o : G.Port) :=
  D ρ i u ≤ 3 ∧ D ρ o u ≤ 1 ∧
  (2 < D ρ i u → R = .root ∨ R = .backward → 0 < S ρ i u) ∧
  (0 < D ρ o u → 2 ≤ S ρ o u ∧ (R = .forward → 2 < S ρ o u) ∧ (R = .reflector → 0 < S ρ i u))

variable (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (e : Layout w v L)
include h a e

theorem borderRole (b) (hb : b ∈ L.pairs) :
    (L.role b = .root ↔ (⟨v,L.outgoing b⟩ : G.Port) = ⟨ℓ,j⟩) ∧
    (L.role b = .forward → Plain L) ∧ (L.role b = .reflector → ¬ Plain L) := by
  by_cases ext : L.role b = .outside
  · have bad := (e.ext b hb ext).2
    have ne : v ≠ ℓ := fun eq => bad (Or.inl eq)
    simp [ext,ne]
  obtain ⟨i,lt,p,role⟩ := e.index b hb ext
  rw [role,←p,←w.root,pure h a e]
  have sig := labels (i := i) w.pos; have pos := w.pos; have bound := w.bound
  have ev : (w.p i).1 = v := congrArg Sigma.fst p
  rw [←ev]
  exact ⟨sig.2.1.trans ⟨fun eq => by rw [eq],w.unique _ _ lt (by omega)⟩,
    fun eq => w.before i ((sig.2.2.1.mp eq).2),fun eq bad => bad (by rw [sig.2.2.2.1.mp eq]; exact w.witness)⟩

theorem inputs (b) (hb : b ∈ L.pairs) (ne : L.role b ≠ .outside) :
    C ρ ⟨v,L.incoming b⟩ t = 2 ∧ C ρ ⟨v,L.outgoing b⟩ t = 0 := by
  obtain ⟨i,_,p,_⟩ := e.index b hb ne
  have cw := (w.cw i).2
  obtain ⟨s,_,f⟩ := painted ρ h a _ (w.cw i).1
  have core := (partner_iff ρ h a _).mpr (w.cw i).1
  have shape := (painted ρ h a _ core).1
  rw [←mates e hb,←p]; unfold Clockwise at cw; unfold Split at s shape; omega

theorem allowSafe (low : ids v < r) {u sealed}
    (early : sealed = false → u ≤ t)
    (allow : ∀ i < w.n, Allow ρ u (label w.k i) (partner (rep x ℓ c) (w.p i)) (w.p i)) (obs) :
    Safe L sealed (node ρ v u obs) := by
  have core (b) (hb : b ∈ L.pairs) (ne : L.role b ≠ .outside) :
      Allow ρ u (L.role b) ⟨v,L.incoming b⟩ ⟨v,L.outgoing b⟩ := by
    obtain ⟨i,lt,p,role⟩ := e.index b hb ne
    have ok := allow i lt; rw [p,mates e hb,←role] at ok; exact ok
  have ext (b) (hb : b ∈ L.pairs) (eq : L.role b = .outside) (p) (side : p = L.incoming b ∨ p = L.outgoing b) :
      D ρ ⟨v,p⟩ u ≤ 2 ∧ (2 ≤ D ρ ⟨v,p⟩ u → 0 < S ρ ⟨v,p⟩ u) := by
    have no := (e.ext b hb eq).2
    have nr : ¬ NonRelay G ids r v := by
      intro nr; unfold NonRelay at nr; have := h.localLeader.1
      exact no (Or.inl (show v = ℓ from h.unique (by omega)))
    apply (MixedZone.split ρ h ⟨v,p⟩ _ nr).1
    rcases side with rfl|rfl
    · rw [←mates e hb,partner_iff ρ h a]; exact no
    · exact no
  refine ⟨?_,fun b hb => (borderRole h a e b hb).2.1,fun b hb => (borderRole h a e b hb).2.2,?_,?_,?_,?_⟩
  · obtain ⟨i⟩ := port ρ h v; obtain ⟨b,hb,_⟩ := findPair e i; exact List.ne_nil_of_mem hb
  · intro b hb ne; obtain ⟨l,g,_⟩ := core b hb ne
    exact ⟨(Nat.le_add_left _ _).trans (show ((ρ.cfg u).queue _).length + _ ≤ 3 from l),
      (Nat.le_add_left _ _).trans (show ((ρ.cfg u).queue _).length + _ ≤ 1 from g)⟩
  · intro f b hb ne
    have bd (p : G.Port) (co : Core ids r x ℓ p) : D ρ p u ≤ C ρ p t :=
      (TrailWire.mono ρ p (early f)).trans ((wire ρ p t).trans_eq (painted ρ h a p co).2.1)
    have co := (point e hb).mp ne
    have l := bd _ ((partner_iff ρ h a _).mpr co); rw [mates e hb] at l
    have g := bd _ co
    obtain ⟨z,y⟩ := inputs h a e b hb ne
    change ((ρ.cfg u).queue ⟨v,L.incoming b⟩).length + ((ρ.cfg u).queue ⟨v,L.outgoing b⟩).length + C ρ ⟨v,L.incoming b⟩ u ≤ 2
    unfold D Config.delivered at l g; unfold C at *; omega
  · intro b hb pos
    let i : G.Port := ⟨v,L.incoming b⟩
    have hit : C ρ i u < D ρ i u := Nat.lt_add_of_pos_left pos
    change MayI _ (C ρ i u) (S ρ i u)
    unfold MayI; split
    next eq => obtain ⟨lim,send⟩ := ext b hb eq _ (Or.inl rfl); exact ⟨hit.trans_le lim,fun ge => send (ge.trans_lt hit)⟩
    next ne => obtain ⟨lim,_,send,_⟩ := core b hb ne; exact ⟨hit.trans_le lim,fun ge => send (ge.trans_lt hit)⟩
  · intro b hb pos
    let o : G.Port := ⟨v,L.outgoing b⟩
    have hit : C ρ o u < D ρ o u := Nat.lt_add_of_pos_left pos
    change MayJ _ (C ρ o u) _ (S ρ o u)
    unfold MayJ; split
    next eq => obtain ⟨lim,send⟩ := ext b hb eq _ (Or.inr rfl); exact ⟨hit.trans_le lim,fun ge => send (ge.trans_lt hit)⟩
    next ne => obtain ⟨_,lim,_,send⟩ := core b hb ne; exact ⟨hit.trans_le lim,send ((Nat.zero_le _).trans_lt hit)⟩

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}

variable (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (e : Layout w v L)
include h a e

theorem preSafe (low : ids v < r) {u} (le : u ≤ t) (obs) : Safe L false (node ρ v u obs) := by
  apply allowSafe h a e low (fun _ => le)
  intro i _
  have bd (p : G.Port) (co : Core ids r x ℓ p) : D ρ p u ≤ C ρ p t :=
    (TrailWire.mono ρ p le).trans ((wire ρ p t).trans_eq (painted ρ h a p co).2.1)
  have co := (w.cw i).1
  have cw := (w.cw i).2
  have l := bd _ ((partner_iff ρ h a _).mpr co); have g := bd _ co
  obtain ⟨s,_,f⟩ := painted ρ h a _ co
  have shape := (painted ρ h a _ ((partner_iff ρ h a _).mpr co)).1
  unfold Clockwise at cw; unfold Split at s shape
  exact ⟨by omega,by omega,fun bad => by omega,fun bad => by omega⟩

private theorem relayStage (low : ids v < r) (ne : v ≠ ℓ) : ∃ obs N, Stage L false (node ρ v t obs) N := by
  have setup : RelaySetup L (x v) := by
    refine ⟨?_,by simp [e.role,ne],?_,fun b hb eq => (e.ext b hb eq).1,h.valid.2.2 v⟩
    · rw [e.pairs]; simp [rep,ne,pairsOf]
    · intro b hb root; exact ne (congrArg Sigma.fst ((borderRole h a e b hb).1.mp root))
  have kind : chunkKind r (ids v) = .relay := by
    have eq := h.localLeader.1; have diff := mt (@h.unique v ℓ) ne
    unfold chunkKind; split_ifs <;> first | rfl | omega
  have reach (u) (le : u ≤ t) : ∃ obs N, Stage L false (node ρ v u obs) N := by
    induction u with
    | zero =>
      refine ⟨0,0,?_⟩
      have init : node ρ v 0 0 = LConfig.init (Machine (chunkCode _ (chunkKind r (ids v))) (x v)) := (execution ρ h.fair v).init
      rw [init,kind]; exact sleep setup
    | succ u ih =>
      obtain ⟨obs,N,st⟩ := ih (by omega)
      obtain ⟨b,eq|op⟩ := (execution ρ h.fair v).next u obs
      · change node ρ v (u+1) b = node ρ v u obs at eq; exact ⟨b,N,by rw [eq]; exact st⟩
      · exact ⟨b,stable st (preSafe h a e low (by omega) obs) op⟩
  exact reach t le_rfl


theorem atBoundary (low : ids v < r) (pick : (lexMin c.store.pi).map Prod.snd = some j) :
    ∃ obs N, Stage L true (node ρ v t obs) N := by
  by_cases ne : v = ℓ
  · subst v
    have setup : CheckSetup L c j := by
      have same : L.pairs = c.store.pi := by rw [e.pairs]; simp [rep]
      refine ⟨same.symm,by simp [e.role],?_,?_,pick,e.order rfl,?_,a.retained.trans (h.valid.2.2 _)⟩
      · intro b hb; rw [(borderRole h a e b hb).1,(e.order rfl b hb).2]; simp
      · intro b hb
        have plain := (pure h a e).mpr (by rintro ⟨p,no⟩; exact no (Or.inl rfl))
        have nr := (borderRole h a e b hb).2.2
        have out := plain b hb
        have notRef : L.role b ≠ .reflector := fun eq => nr eq plain
        cases eq : L.role b <;> simp [eq] at out notRef ⊢
      · rw [same]; exact a.circle.pair
    exact ⟨0,_,WaveRules.check setup a.status (funext a.sent) (funext a.used)⟩
  obtain ⟨obs,N,st⟩ := relayStage h a e low ne
  have on : (ρ.cfg t).enabled ℓ = true := by rw [Config.enabled,a.status]; rfl
  have off : (node ρ v t obs).enabled = false := by
    rw [enabled]; exact Bool.eq_false_iff.mpr fun act => ne (SchedulerGate.uniqueEnabled ρ t v ℓ act on)
  exact ⟨obs,N,initialOff st (preSafe h a e low le_rfl obs) off (fun b hb co => (inputs h a e b hb co).1.ge)⟩

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}

structure Setup (w : Walk ρ ℓ t c j) (m : Fin (G.deg ℓ) → Fin (G.deg ℓ)) (P : ∀ v, Plan (G.deg v)) : Prop where
  hyp : Mixed ρ ℓ
  cut : Ready ρ ℓ t m c
  pick : (lexMin c.store.pi).map Prod.snd = some j
  plan : ∀ v, Layout w v (P v)

def Active (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (P : ∀ v, Plan (G.deg v)) (u : ℕ) :=
  ∀ v, ids v < r → ∃ obs N, Stage (P v) true (node ρ v u obs) N

def prev (n i : ℕ) := if i = 0 then n-1 else i-1

def F (w : Walk ρ ℓ t c j) (u i : ℕ) := 2 < S ρ (w.p i) u
def B (w : Walk ρ ℓ t c j) (u i : ℕ) := 0 < S ρ (G.link (w.p i)) u

variable (H : Setup w m P)
include H

theorem backPort (i) : partner (rep x ℓ c) (w.p i) = G.link (w.p (prev w.n i)) := by
  have hn := w.pos.trans w.bound
  cases i with
  | zero =>
    have eq := incoming ρ H.hyp H.cut w (w.n-1)
    rw [Nat.sub_add_cancel hn,w.wrap] at eq; exact eq
  | succ i => exact incoming ρ H.hyp H.cut w i

theorem indexed {i} (lt : i < w.n) {R : WaveRules.Role → G.Port → G.Port → Prop}
    (all : ∀ v, ids v < r → ∀ b ∈ (P v).pairs, R ((P v).role b) ⟨v,(P v).incoming b⟩ ⟨v,(P v).outgoing b⟩) :
    R (label w.k i) (G.link (w.p (prev w.n i))) (w.p i) := by
  suffices aux : ∀ v p, w.p i = (⟨v,p⟩ : G.Port) → R (label w.k i) (G.link (w.p (prev w.n i))) (w.p i) from aux _ _ rfl
  intro v p eq; obtain ⟨b,hb,rfl,role⟩ := row H.hyp H.cut (H.plan v) i lt p eq
  have low := noCount ρ H.hyp (w.cw i).1; rw [eq] at low
  rw [←backPort H,eq,mates (H.plan v) hb,←role]; exact all v low b hb

theorem cause {u} (act : Active ρ P u) (i) (lt : i < w.n) :
    S ρ (G.link (w.p (prev w.n i))) u ≤ 1 ∧ S ρ (w.p i) u ≤ 3 ∧
    (B w u (prev w.n i) → if i = w.k then F w u (prev w.n i) else B w u i) ∧
    (F w u i → i ≠ 0 → if i = w.k then B w u i else F w u (prev w.n i)) := by
  have val := indexed H lt (R := fun R p q => Paid R (C ρ p u) (C ρ q u) (S ρ p u) (S ρ q u))
    (fun v low b hb => by obtain ⟨_,_,st⟩ := act v low; exact debt st b hb)
  have sig := labels (i := i) w.pos
  obtain ⟨l,g,b,f⟩ := val sig.1
  have bd (p) : C ρ p u ≤ S ρ (G.link p) u := (Nat.le_add_left _ _).trans (wire ρ p u)
  have left := bd (G.link (w.p (prev w.n i))); rw [G.link_involutive] at left
  have right := bd (w.p i)
  refine ⟨l,g,fun hit => ?_,fun hit ne => ?_⟩
  · specialize b hit; simp only [sig.2.2.2.1] at b; by_cases e : i = w.k
    · rw [if_pos e] at b ⊢; exact b.trans_le left
    · rw [if_neg e] at b ⊢; exact b.trans_le right
  · specialize f hit (mt sig.2.1.mp ne); simp only [sig.2.2.2.1] at f
    by_cases e : i = w.k
    · rw [if_pos e] at f ⊢; exact f.trans_le right
    · rw [if_neg e] at f ⊢; exact f.trans_le left

theorem order {u} (act : Active ρ P u) : FourWaves.Order w.n w.k (F w u) (B w u) := by
  have pos := w.pos; have bound := w.bound
  refine ⟨pos,bound,?_,?_,?_,?_,?_⟩
  · intro i lt ne hit
    simpa [ne,prev] using (cause H act _ lt).2.2.2 hit (by omega)
  · intro i lt ne hit
    simpa [ne] using (cause H act _ lt).2.2.1 hit
  · simpa [prev,Nat.ne_of_gt pos] using (cause H act _ bound).2.2.1
  · simpa [prev,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)] using (cause H act 0 (by omega)).2.2.1
  · intro hit; simpa using (cause H act _ bound).2.2.2 hit (by omega)

theorem safe {u} (le : t ≤ u) (act : Active ρ P u) (v) (low : ids v < r) (obs) :
    Safe (P v) true (node ρ v u obs) := by
  apply allowSafe H.hyp H.cut (H.plan v) low (by simp)
  intro i lt; rw [backPort H]
  have pos := w.pos; have bound := w.bound
  have prevlt : prev w.n i < w.n := by unfold prev; split <;> omega
  have small : S ρ (G.link (w.p i)) u ≤ 1 := by
    by_cases e : i+1 < w.n
    · exact (cause H act _ e).1
    · have eq : prev w.n 0 = i := by simp [prev]; omega
      simpa only [eq] using (cause H act 0 (by omega)).1
  have large := (cause H act _ prevlt).2.1
  have l := wire ρ (G.link (w.p (prev w.n i))) u; rw [G.link_involutive] at l
  have g := wire ρ (w.p i) u
  have sig := labels (i := i) pos
  obtain ⟨first,second,front,last⟩ := FourWaves.first (order H act)
  refine ⟨l.trans large,g.trans small,?_,?_⟩
  · intro hit role; have f : F w u (prev w.n i) := hit.trans_le l
    rcases role with e|e
    · have := sig.2.1.mp e; subst i; exact last f
    · have := sig.2.2.2.2.mp e; exact second _ (by unfold prev; split <;> omega) prevlt f
  · intro hit; have b : B w u i := hit.trans_le g
    have eq : S ρ (w.p i) t = 2 := (w.cw i).2
    refine ⟨eq.ge.trans (QuietExit.sentMono ρ le _),fun e => first i (sig.2.2.1.mp e).2 b,?_⟩
    intro e; have := sig.2.2.2.1.mp e; subst i
    simpa [prev,Nat.ne_of_gt pos,B] using front b

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}
variable (H : Setup w m P)
include H

theorem active {u} (le : t ≤ u) : Active ρ P u := by
  induction u,le using Nat.le_induction with
  | base => exact fun v low => atBoundary H.hyp H.cut (H.plan v) low H.pick
  | succ u le ih =>
    intro v low; obtain ⟨obs,N,st⟩ := ih v low
    obtain ⟨b,eq|op⟩ := (execution ρ H.hyp.fair v).next u obs
    · change node ρ v (u+1) b = node ρ v u obs at eq; exact ⟨b,N,by rw [eq]; exact st⟩
    · exact ⟨b,stable st (safe H le ih v low obs) op⟩

theorem drain (v : G.V) (low : ids v < r) (u) : ∃ z, t ≤ z ∧ u ≤ z ∧
    Settled (P v) (fun i => ((ρ.cfg z).queue ⟨v,i⟩).length) (fun i => C ρ ⟨v,i⟩ z) (fun i => S ρ ⟨v,i⟩ z) ∧
    (Counts (P v) (fun i => S ρ ⟨v,i⟩ z) (fun i => C ρ ⟨v,i⟩ z) → (ρ.cfg z).status v = .completed (output (P v))) := by
  obtain ⟨a,aw⟩ := (execution ρ H.hyp.fair v).awake
  have later (k) (le : t ≤ k) : ∃ z, k ≤ z ∧ (ρ.cfg z).enabled v = false := by
    obtain ⟨obs,N,st⟩ := active H le v low
    induction N using Nat.strong_induction_on generalizing k obs with
    | h N ih =>
      cases on : (ρ.cfg k).enabled v with
      | false => exact ⟨k,le_rfl,on⟩
      | true =>
        obtain ⟨b,op⟩ := (execution ρ H.hyp.fair v).go k obs ((enabled ρ v k obs).trans on)
        obtain ⟨M,lt,next⟩ := WaveRules.step st (safe H le (active H le) v low obs) op
        obtain ⟨z,uz,off⟩ := ih M lt (k+1) (by omega) b next
        exact ⟨z,by omega,off⟩
  obtain ⟨z,le,off⟩ := later (max t (max u a)) (by omega)
  have tz : t ≤ z := by omega
  obtain ⟨obs,_,st⟩ := active H tz v low
  exact ⟨z,tz,by omega,quiet st (safe H tz (active H tz) v low obs) (aw z (by omega) obs) ((enabled ρ v z obs).trans off)⟩

theorem still (i) (lt : i < w.n) (u) :
    let p := G.link (w.p (prev w.n i))
    let q := w.p i
    ∃ z, u ≤ z ∧ Closed (label w.k i) (C ρ p z) (C ρ q z) (S ρ p z) (S ρ q z)
      ((ρ.cfg z).queue p).length ((ρ.cfg z).queue q).length := by
  have aux (v : G.V) (p : Fin (G.deg v)) (eq : w.p i = ⟨v,p⟩) :
      ∃ z, u ≤ z ∧ Settled (P v) (fun i => ((ρ.cfg z).queue ⟨v,i⟩).length) (fun i => C ρ ⟨v,i⟩ z) (fun i => S ρ ⟨v,i⟩ z) := by
    have low := noCount ρ H.hyp (w.cw i).1; rw [eq] at low
    obtain ⟨z,_,le,ok,_⟩ := drain H v low u; exact ⟨z,le,ok⟩
  dsimp only; rw [←backPort H]
  generalize ee : w.p i = q; obtain ⟨v,p⟩ := q
  obtain ⟨b,hb,rfl,role⟩ := row H.hyp H.cut (H.plan v) i lt p ee
  obtain ⟨z,le,ok⟩ := aux v _ ee
  rw [mates (H.plan v) hb,←role]; exact ⟨z,le,ok b hb⟩

def Forward (w : Walk ρ ℓ t c j) (i) := ∃ u, F w u i
def Reverse (w : Walk ρ ℓ t c j) (i) := ∃ u, B w u i

theorem flow (i) (lt : i < w.n) :
    (Forward w (prev w.n i) → if i = w.k then Reverse w (prev w.n i) else Forward w i) ∧
    (Reverse w i → if i = w.k then Forward w i else Reverse w (prev w.n i)) := by
  have sig := labels (i := i) w.pos
  constructor
  · rintro ⟨u,hit⟩
    obtain ⟨y,arr⟩ := TrailWire.arrive ρ H.hyp.fair (G.link (w.p (prev w.n i))) u
    rw [G.link_involutive] at arr
    obtain ⟨z,le,ok⟩ := still H i lt y
    have full := Nat.lt_of_lt_of_le hit (arr.trans (TrailWire.mono ρ _ le))
    split
    next eq => exact ⟨z,ok.front (sig.2.2.2.1.mpr eq) full⟩
    next ne => exact ⟨z,ok.left sig.1 (mt sig.2.2.2.1.mp ne) full⟩
  · rintro ⟨u,hit⟩
    obtain ⟨y,arr⟩ := TrailWire.arrive ρ H.hyp.fair (w.p i) u
    obtain ⟨z,le,ok⟩ := still H i lt y
    have full := Nat.lt_of_lt_of_le hit (arr.trans (TrailWire.mono ρ _ le))
    split
    next eq => exact ⟨z,ok.back (sig.2.2.2.1.mpr eq) full⟩
    next ne => exact ⟨z,ok.right sig.1 (mt sig.2.2.2.1.mp ne) full⟩

theorem complete : ∀ i < w.n, Forward w i ∧ Reverse w i := by
  have pos := w.pos; have bound := w.bound
  obtain ⟨z,_,ok⟩ := still H 0 (by omega) 0
  refine FourWaves.complete pos bound ⟨z,ok.root (by simp [label])⟩ ?_ ?_ ?_ ?_ ?_
  · intro i lt ne; simpa [prev,ne] using (flow H _ lt).1
  · intro i lt ne; simpa [prev,ne] using (flow H _ lt).2
  · simpa [prev,Nat.ne_of_gt pos] using (flow H _ bound).1
  · simpa [prev,Ne.symm (Nat.ne_of_gt pos)] using (flow H 0 (by omega)).2
  · simpa using (flow H _ bound).2

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}
variable (H : Setup w m P)
include H

theorem target (i) (lt : i < w.n) :
    let p := partner (rep x ℓ c) (w.p i)
    let q := w.p i
    ∃ y, ∀ u, y ≤ u → t ≤ u → S ρ p u = 1 ∧ S ρ q u = 3 ∧ 2 < D ρ p u ∧ 0 < D ρ q u := by
  have pos := w.pos; have bound := w.bound
  have prevlt : prev w.n i < w.n := by unfold prev; split <;> omega
  obtain ⟨⟨a,f⟩,⟨b,g⟩⟩ := complete H i lt
  obtain ⟨⟨c',p⟩,⟨d,q⟩⟩ := complete H _ prevlt
  obtain ⟨z,l⟩ := TrailWire.arrive ρ H.hyp.fair (G.link (w.p (prev w.n i))) c'
  rw [G.link_involutive] at l
  obtain ⟨s,r'⟩ := TrailWire.arrive ρ H.hyp.fair (w.p i) b
  dsimp only; rw [backPort H]
  refine ⟨max (max a d) (max z s),fun u le tu => ?_⟩
  obtain ⟨small,large,_⟩ := cause H (active H tu) i lt
  have x1 := Nat.lt_of_lt_of_le q (QuietExit.sentMono ρ (show d ≤ u by omega) _)
  have x3 := Nat.lt_of_lt_of_le f (QuietExit.sentMono ρ (show a ≤ u by omega) _)
  exact ⟨le_antisymm small x1,le_antisymm large x3,
    Nat.lt_of_lt_of_le p (l.trans (TrailWire.mono ρ _ (by omega))),
    Nat.lt_of_lt_of_le g (r'.trans (TrailWire.mono ρ _ (by omega)))⟩

theorem each (v : G.V) (low : ids v < r) (b) (hb : b ∈ (P v).pairs) :
    let i : G.Port := ⟨v,(P v).incoming b⟩
    let o : G.Port := ⟨v,(P v).outgoing b⟩
    ∃ z, ∀ u, z ≤ u → t ≤ u →
      Closed ((P v).role b) (C ρ i u) (C ρ o u) (S ρ i u) (S ρ o u) ((ρ.cfg u).queue i).length ((ρ.cfg u).queue o).length →
      Goal ((P v).role b) (C ρ i u) (C ρ o u) (S ρ i u) (S ρ o u) := by
  dsimp only
  by_cases ext : (P v).role b = .outside
  · have out := ((H.plan v).ext b hb ext).2
    have nr : ¬ NonRelay G ids r v := by
      intro nr; have := H.hyp.localLeader.1; unfold NonRelay at nr
      exact out (Or.inl (show v = ℓ from H.hyp.unique (by omega)))
    have left : ¬ Core ids r x ℓ ⟨v,(P v).incoming b⟩ := by
      rw [←mates (H.plan v) hb,partner_iff ρ H.hyp H.cut]; exact out
    obtain ⟨s,si⟩ := (MixedZone.split ρ H.hyp _ left nr).2
    obtain ⟨z,so⟩ := (MixedZone.split ρ H.hyp _ out nr).2
    refine ⟨max s z,fun u le _ _ => ?_⟩
    obtain ⟨ci,vi⟩ := si u (by omega)
    obtain ⟨co,vo⟩ := so u (by omega)
    simp [Goal,ext,ci,vi,co,vo]
  · obtain ⟨i,lt,eq,_⟩ := (H.plan v).index b hb ext
    obtain ⟨z,go⟩ := target H i lt
    refine ⟨z,fun u le tu quiet => ?_⟩
    have ans := go u le tu; rw [eq,mates (H.plan v) hb] at ans
    obtain ⟨si,so,di,dj⟩ := ans
    obtain ⟨ci,co⟩ := quiet.consumed ext di dj
    simp [Goal,ext,ci,co,si,so]

def result (x : ∀ v, CIO G v) (ids : G.V → ℕ) (r : ℕ) (P : ∀ v, Plan (G.deg v)) (v : G.V) : CIO G v :=
  if ids v < r then output (P v) else x v

theorem returns : ρ.Outputs (result x ids r P) := by
  intro v; unfold result
  split
  next low =>
    have all (b) : ∃ z, ∀ u, z ≤ u → t ≤ u →
        Settled (P v) (fun i => ((ρ.cfg u).queue ⟨v,i⟩).length) (fun i => C ρ ⟨v,i⟩ u) (fun i => S ρ ⟨v,i⟩ u) →
        b ∈ (P v).pairs →
        Goal ((P v).role b) (C ρ ⟨v,(P v).incoming b⟩ u) (C ρ ⟨v,(P v).outgoing b⟩ u)
          (S ρ ⟨v,(P v).incoming b⟩ u) (S ρ ⟨v,(P v).outgoing b⟩ u) := by
      by_cases hb : b ∈ (P v).pairs
      · obtain ⟨z,go⟩ := each H v low b hb
        exact ⟨z,fun u le tu off _ => go u le tu (off b hb)⟩
      · exact ⟨0,fun _ _ _ _ mem => (hb mem).elim⟩
    choose f hf using all
    obtain ⟨z,tz,le,off,done⟩ := drain H v low (Finset.univ.sup f)
    exact ⟨z,done (fun b hb => hf b z ((Finset.le_sup (f := f) (Finset.mem_univ b)).trans le) tz off hb)⟩
  next high => exact countDone ρ H.hyp v (le_of_not_gt high)

end EulerianLE.MixedZone

namespace EulerianLE.WaveParity
open CheckCycles
variable {G : Network} {M N : ∀ v, Pairs (G.deg v)}

private theorem pairs {α : Type} [DecidableEq α] (f : α → α) (inv : Function.Involutive f)
    (ne : ∀ p, f p ≠ p) (K : Finset α) (closed : ∀ p ∈ K, f p ∈ K) : Even K.card := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases h : K.Nonempty
    · obtain ⟨p,hp⟩ := h
      have hf : f p ∈ K.erase p := Finset.mem_erase.mpr ⟨ne _,closed p hp⟩
      have sub : (K.erase p).erase (f p) ⊂ K :=
        lt_trans (Finset.erase_ssubset hf) (Finset.erase_ssubset hp)
      have even := ih _ sub (by
        intro q hq; rw [Finset.mem_erase,Finset.mem_erase] at hq ⊢
        exact ⟨fun e => hq.2.1 (inv.injective e),fun eq => hq.1 ((inv q).symm.trans (congrArg f eq)),closed q hq.2.2⟩)
      obtain ⟨i,eq⟩ := even
      have := Finset.card_erase_add_one hp
      have := Finset.card_erase_add_one hf
      exact ⟨i+1,by omega⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The original component stays connected when a single pair is removed
from it: a cut separating the two ends would have both parities. -/
theorem reconnect (pair : ∀ v, IsPairing (M v)) (core : G.Port → Prop)
    (links : ∀ p, core p → core (G.link p)) (swap : ∀ p, core p → core (partner M p))
    (a : G.Port) (inside : core a)
    (keep : ∀ p, core p → p ≠ a → p ≠ partner M a → SameCircuit N p (partner M p)) :
    SameCircuit N a (partner M a) := by
  classical
  let K := Finset.univ.filter (fun p => core p ∧ SameCircuit N a p)
  have mem (p) : p ∈ K ↔ core p ∧ SameCircuit N a p := by simp [K]
  have self := (mem a).mpr ⟨inside,.refl _⟩
  by_contra bad
  have even := pairs G.link G.link_involutive G.link_ne K (by
    intro p hp; obtain ⟨c,path⟩ := (mem p).mp hp
    exact (mem _).mpr ⟨links p c,.trans _ _ _ path (.rel _ _ (Or.inl rfl))⟩)
  have odd := pairs (partner M) (fun p => (TrailMate.mate pair p).2) (fun p => (TrailMate.mate pair p).1) (K.erase a) (by
    intro p hp; obtain ⟨ne,rest⟩ := Finset.mem_erase.mp hp
    obtain ⟨c,path⟩ := (mem _).mp rest
    have diff : p ≠ partner M a := fun eq => bad (eq ▸ path)
    exact Finset.mem_erase.mpr ⟨fun eq => diff ((TrailMate.mate pair p).2.symm.trans (congrArg (partner M) eq)),
      (mem _).mpr ⟨swap p c,.trans _ _ _ path (keep p c ne diff)⟩⟩)
  obtain ⟨i,eq⟩ := even; obtain ⟨j,eq'⟩ := odd; have := Finset.card_erase_add_one self; omega

theorem matchPort (pair : ∀ v, IsPairing (M v)) {v : G.V} {b} (mem : b ∈ M v) :
    partner M ⟨v,b.1⟩ = ⟨v,b.2⟩ := by
  have hit := lookup ((pair v).nodup_iff.mpr (List.nodup_finRange _)) (p := b.1) (q := b.2) (Or.inl mem)
  simp [partner,hit]

theorem edge (pair : ∀ v, IsPairing (M v)) {v : G.V} {b} (mem : b ∈ M v) :
    SameCircuit M ⟨v,b.1⟩ ⟨v,b.2⟩ := .rel _ _ (Or.inr (matchPort pair mem).symm)

theorem cover (pair : ∀ v, IsPairing (M v)) (v : G.V) (p : Fin (G.deg v)) :
    ∃ b ∈ M v, p = b.1 ∨ p = b.2 := by
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp ((pair v).mem_iff.mpr (List.mem_finRange p))
  exact ⟨b,hb,by simpa using hp⟩

theorem lift (pair : ∀ v, IsPairing (M v)) (all : ∀ v b, b ∈ M v → SameCircuit N ⟨v,b.1⟩ ⟨v,b.2⟩)
    {p q} (old : SameCircuit M p q) : SameCircuit N p q := by
  induction old with
  | refl => exact .refl _
  | rel p q eq =>
    rcases eq with eq|rfl
    · exact .rel _ _ (Or.inl eq)
    obtain ⟨v,p⟩ := p; obtain ⟨b,hb,rfl|rfl⟩ := cover pair v p
    · rw [matchPort pair hb]; exact all v b hb
    · have eq := (TrailMate.mate pair ⟨v,b.1⟩).2; rw [matchPort pair hb] at eq
      rw [eq]; exact .symm _ _ (all v b hb)
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

end EulerianLE.WaveParity

namespace EulerianLE.WaveParity
variable {G : Network} {M N : ∀ v, Pairs (G.deg v)}

theorem spliceLift (pair : ∀ v, IsPairing (M v)) (core : G.Port → Prop)
    (links : ∀ p, core p → core (G.link p)) (swap : ∀ p, core p → core (partner M p))
    (v : G.V) (a b : Fin (G.deg v) × Fin (G.deg v)) (ha : a ∈ M v) (hb : b ∈ M v)
    (inside : core ⟨v,a.1⟩) (outside : ¬ core ⟨v,b.1⟩)
    (diff : ∀ u, u ≠ v → N u = M u) (here : N v = splice (M v) a b) :
    (∀ u, IsPairing (N u)) ∧ SameCircuit N ⟨v,a.1⟩ ⟨v,b.1⟩ ∧
    ∀ p q, SameCircuit M p q → SameCircuit N p q := by
  have pair' (u) : IsPairing (N u) := by
    by_cases e : u = v
    · subst u; rw [here]; exact CheckOrient.splicePairing (pair v) ha hb (by rintro rfl; contradiction)
    · rw [diff _ e]; exact pair u
  have fst : SameCircuit N ⟨v,a.1⟩ ⟨v,b.2⟩ := edge pair' (b := (a.1,b.2)) (by simp [here,splice])
  have snd : SameCircuit N ⟨v,b.1⟩ ⟨v,a.2⟩ := edge pair' (b := (b.1,a.2)) (by simp [here,splice])
  have kept (d) (hd : d ∈ M v) (na : d ≠ a) (nb : d ≠ b) : d ∈ N v := by
    rw [here,splice]
    exact List.mem_append_left _ ((List.mem_erase_of_ne nb).mpr ((List.mem_erase_of_ne na).mpr hd))
  have back : SameCircuit N ⟨v,a.1⟩ ⟨v,a.2⟩ := by
    rw [←matchPort pair ha]
    apply reconnect pair core links swap _ inside
    rintro ⟨u,p⟩ co left right
    rw [matchPort pair ha] at right
    obtain ⟨d,hd,hp⟩ := cover pair u p
    have mem : d ∈ N u := by
      by_cases eq : u = v
      · subst u; apply kept d hd
        · rintro rfl; rcases hp with rfl|rfl <;> contradiction
        · rintro rfl; apply outside; rcases hp with rfl|rfl
          · exact co
          · have e := (TrailMate.mate pair ⟨v,d.1⟩).2; rw [matchPort pair hd] at e
            exact e ▸ swap _ co
      · rw [diff _ eq]; exact hd
    rcases hp with rfl|rfl
    · rw [matchPort pair hd]; exact edge pair' mem
    · have e := (TrailMate.mate pair ⟨u,d.1⟩).2; rw [matchPort pair hd] at e
      rw [e]; exact .symm _ _ (edge pair' mem)
  have meet : SameCircuit N ⟨v,a.1⟩ ⟨v,b.1⟩ := .trans _ _ _ back (.symm _ _ snd)
  refine ⟨pair',meet,fun _ _ => lift pair ?_⟩
  intro u d hd; by_cases e : u = v
  · subst u
    by_cases na : d = a
    · subst d; exact back
    by_cases nb : d = b
    · subst d; exact .trans _ _ _ (.symm _ _ meet) fst
    exact edge pair' (kept d hd na nb)
  · exact edge pair' (by rw [diff _ e]; exact hd)

end EulerianLE.WaveParity

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}
variable (H : Setup w m P)
include H

theorem firstSide (v) (b) (hb : b ∈ (P v).pairs) :
    (P v).role b ≠ .outside ↔ Core ids r x ℓ ⟨v,b.1⟩ := by
  rw [point (H.plan v) hb]
  have sides := (P v).sides b hb
  rcases sides with e|e
  · have eq : b.1 = (P v).incoming b := congrArg Prod.fst e
    rw [eq,←mates (H.plan v) hb,partner_iff ρ H.hyp H.cut]
  · have eq : b.1 = (P v).outgoing b := congrArg Prod.fst e
    rw [eq]

theorem elsewhere (v : G.V) (ne : v ≠ (w.p w.k).1) :
    pairsOf G (result x ids r P) v = rep x ℓ c v := by
  have same := (H.plan v).pairs
  by_cases low : ids v < r
  · have no : (P v).pairs.find? (fun b => ((P v).role b).bit) = none := by
      apply List.find?_eq_none.mpr; intro b hb
      have diff : (P v).role b ≠ .reflector := by
        intro eq
        obtain ⟨i,_,p,role⟩ := (H.plan v).index b hb (by simp [eq])
        have := (labels w.pos).2.2.2.1.mp (role.symm.trans eq)
        subst i; exact ne (congrArg Sigma.fst p.symm)
      cases e : (P v).role b <;> simp [e,WaveRules.Role.bit] at diff ⊢
    simp [pairsOf,result,low,output,spliceAt,no,←same]
  · have diff : v ≠ ℓ := by rintro rfl; have := H.hyp.localLeader.1; omega
    simp [pairsOf,result,low,rep,diff]

omit H in
private theorem selected {α : Type} {xs : List α} {test : α → Bool} (ok : ∃ b ∈ xs, test b = true) :
    ∃ b ∈ xs, test b = true ∧ xs.find? test = some b := by
  cases e : xs.find? test with
  | some b => exact ⟨b,List.mem_of_find?_eq_some e,List.find?_some e,rfl⟩
  | none => obtain ⟨a,ha,hit⟩ := ok; exact (List.find?_eq_none.mp e a ha hit).elim

theorem here (v : G.V) (p : Fin (G.deg v)) (eq : w.p w.k = ⟨v,p⟩) :
    ∃ a ∈ rep x ℓ c v, ∃ b ∈ rep x ℓ c v,
      Core ids r x ℓ ⟨v,a.1⟩ ∧ ¬ Core ids r x ℓ ⟨v,b.1⟩ ∧
      pairsOf G (result x ids r P) v = splice (rep x ℓ c v) a b := by
  have low := noCount ρ H.hyp (w.cw w.k).1; rw [eq] at low
  have border := w.witness; rw [eq] at border
  have ne : v ≠ ℓ := by intro same; obtain ⟨i,bad⟩ := border; exact bad (Or.inl same)
  have ext : ¬ Plain (P v) := fun pl => (pure H.hyp H.cut (H.plan v)).mp pl border
  unfold Plain at ext; push Not at ext
  obtain ⟨a,ma,bit,wit⟩ := selected (xs := (P v).pairs) (test := fun a => ((P v).role a).bit) (by
    obtain ⟨z,hz,_,e⟩ := row H.hyp H.cut (H.plan v) _ w.bound p eq
    exact ⟨z,hz,by rw [e,(labels w.pos).2.2.2.1.mpr rfl]; rfl⟩)
  obtain ⟨b,mb,cls,sel⟩ := selected (xs := (P v).pairs) (test := fun b => decide (((P v).role b).cls = .counting)) (by
    obtain ⟨z,hz,e⟩ := ext; exact ⟨z,hz,by simp [e,WaveRules.Role.cls]⟩)
  have same := (H.plan v).pairs
  rw [←same]
  refine ⟨a,ma,b,mb,(firstSide H v a ma).mp ?_,mt (firstSide H v b mb).mpr ?_,?_⟩
  · intro out; rw [out] at bit; contradiction
  · cases e : (P v).role b <;> simp [e,WaveRules.Role.cls] at cls ⊢
  · change (result x ids r P v).2 = _
    have lt : ids v < r := low
    simp [result,lt,output,(H.plan v).role,ne,spliceAt,wit,sel]

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}
variable (H : Setup w m P)
include H

theorem valid : ValidConfig G ids (r+1) (result x ids r P) := by
  let v := (w.p w.k).1
  let N := pairsOf G (result x ids r P)
  obtain ⟨a,ha,b,hb,inside,outside,eq⟩ := here H v (w.p w.k).2 rfl
  obtain ⟨pair,meet,keep⟩ := WaveParity.spliceLift (N := N) (pairing ρ H.hyp H.cut)
    (Core ids r x ℓ) (fun _ => cross ρ H.hyp) (fun p => (partner_iff ρ H.hyp H.cut p).mpr)
    v a b ha hb inside outside (elsewhere H) eq
  refine ⟨pair,?_,?_⟩
  · intro p
    by_cases co : Core ids r x ℓ p
    · obtain ⟨q,old,high⟩ := escape ρ H.hyp H.cut outside
      have reach := keep _ _ (connect ρ H.hyp H.cut co inside)
      exact ⟨q,.trans _ _ _ reach (.trans _ _ _ meet (keep _ _ old)),Nat.succ_le_succ high⟩
    · obtain ⟨q,old,high⟩ := escape ρ H.hyp H.cut co
      exact ⟨q,keep _ _ old,Nat.succ_le_succ high⟩
  · intro u; unfold result; split; rfl; exact H.hyp.valid.2.2 u

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone

theorem finish (G : Network) (hG : G.IsEulerian) (ids : G.V → ℕ) (hid : Function.Injective ids)
    (r : ℕ) (hr : 1 ≤ r) (x : ∀ u, CIO G u) (hx : ValidConfig G ids r x)
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (hρ : IsFair ρ)
    (ℓ : G.V) (hℓ : IsLocalLeader ids r (pairsOf G x) ℓ) (hc : ∃ u, r ≤ ids u) :
    ∃ y, ρ.Outputs y ∧ ValidConfig G ids (r + 1) y := by
  have h : Mixed ρ ℓ := ⟨hG,hid,hr,hx,hρ,hℓ,hc⟩
  obtain ⟨t,m,c,a⟩ := cutExists ρ h
  obtain ⟨j,cw,pick⟩ := launch ρ h a
  obtain ⟨w⟩ := walk ρ h a cw
  choose P plan using layout h a w
  have H : Setup w m P := ⟨h,a,pick,plan⟩
  exact ⟨_,returns H,valid H⟩

end EulerianLE.MixedZone

namespace EulerianLE.RoundTwelve

variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}

theorem lastLeader (g : G.IsEulerian) (inj : Function.Injective ids) (valid : ValidConfig G ids r x)
    (last : ∀ v, ids v < r) : ∃ ℓ, IsLocalLeader ids r (pairsOf G x) ℓ := by
  obtain ⟨p⟩ := g.2.1
  obtain ⟨q,_,nr⟩ := valid.2.1 p
  have top (v) (high : NonRelay G ids r v) : ids v + 1 = r := by
    have := last v; unfold NonRelay at high; omega
  refine ⟨q.1,top _ nr,?_⟩
  intro i
  obtain ⟨z,hit,high,_⟩ := TrailMate.successor (pp := pairsOf G x) valid.1 ⟨q.1,i⟩ nr
  exact ⟨z,hit,inj (Nat.succ.inj ((top _ high).trans (top _ nr).symm))⟩

theorem progress (g : G.IsEulerian) (inj : Function.Injective ids) (pos : 1 ≤ r) (valid : ValidConfig G ids r x)
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (fair : IsFair ρ) :
    ∃ y, ρ.Outputs y ∧ ((∃ u, r ≤ ids u) → ValidConfig G ids (r+1) y) ∧
      ((∀ u, ids u < r) → ∃ ℓ, ids ℓ + 1 = r ∧ SuccessfulWith G y ℓ ∧
        ∀ w, w ≠ ℓ → ∀ tw tℓ, ρ.CompletesAt w tw → ρ.CompletesAt ℓ tℓ → tw < tℓ) := by
  by_cases high : ∃ u, r ≤ ids u
  · have next : ∃ y, ρ.Outputs y ∧ ValidConfig G ids (r+1) y := by
      by_cases localExists : ∃ ℓ, IsLocalLeader ids r (pairsOf G x) ℓ
      · obtain ⟨ℓ,lead⟩ := localExists
        exact MixedZone.finish G g ids inj r pos x valid ρ fair ℓ lead high
      · exact RoundEndpoints.output ρ ⟨g,inj,pos,valid,fair,localExists⟩
    obtain ⟨y,done,ok⟩ := next; obtain ⟨u,hu⟩ := high
    exact ⟨y,done,fun _ => ok,fun last => (not_lt_of_ge hu (last u)).elim⟩
  · have last : ∀ u, ids u < r := fun u => lt_of_not_ge (fun hu => high ⟨u,hu⟩)
    obtain ⟨ℓ,lead⟩ := lastLeader g inj valid last
    obtain ⟨y,done,ok,strict,_⟩ := CircleCut.finish G g ids inj r pos x valid ρ fair ℓ lead last
    exact ⟨y,done,fun h => (high h).elim,fun _ => ⟨ℓ,lead.1,ok,strict⟩⟩

theorem finish (G : Network) (hG : G.IsEulerian) (ids : G.V → ℕ)
    (hid : Function.Injective ids) (r : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r ≤ IDmax G ids + 1) :
    IsComposable (roundAlg G ids r) {x | ValidConfig G ids r x} ∧
    ∀ x, ValidConfig G ids r x → ∀ ρ : Run ((roundAlg G ids r).progs x) (stdTag _), IsFair ρ →
      (∀ p, ∃ t, ∀ t', t ≤ t' → (ρ.cfg t').sent p + (ρ.cfg t').consumed p = 4) ∧
      ((∃ u, r ≤ ids u) → ∃ y, ρ.Outputs y ∧ ValidConfig G ids (r + 1) y) ∧
      ((∀ u, ids u < r) → ∃ y ℓ, ρ.Outputs y ∧ SuccessfulWith G y ℓ) := by
  have term : TerminatesOn (roundAlg G ids r) {x | ValidConfig G ids r x} := by
    intro x hx ρ fair v
    obtain ⟨y,done,_⟩ := progress hG hid hr₁ (x := x) hx ρ fair
    exact ⟨y v,done v⟩
  have cond (x : ∀ u, CIO G u) (hx : ValidConfig G ids r x) (v) :=
    chunkConditions r hr₁ (ids v) (G.deg v) (x v) (hx.1 v)
  refine ⟨fromConditions _ _ term 4 (fun x hx v => (cond x hx v).1)
    (fun x hx v => (cond x hx v).2.1) (fun x hx v => (cond x hx v).2.2),?_⟩
  intro x hx ρ fair
  obtain ⟨y,done,next,last⟩ := progress hG hid hr₁ hx ρ fair
  refine ⟨?_,fun high => ⟨y,done,next high⟩,?_⟩
  · rintro ⟨v,i⟩
    obtain ⟨t,ht⟩ := done v
    refine ⟨t,fun u le => ?_⟩
    obtain ⟨obs,reach⟩ := LocalHistory.reachable ρ u v
    exact PulseAccounting.spentOnExit (cond x hx v).2.1 reach (QuietExit.frozen ρ le ht).1 i
  · intro h; obtain ⟨ℓ,_,ok,_⟩ := last h; exact ⟨y,ℓ,done,ok⟩

end EulerianLE.RoundTwelve

namespace EulerianLE.RoundZero
open LocalHistory PairEvaluation
variable {d : ℕ}

theorem pairing (even : Even d) : IsPairing (initPairs d) := by
  let g (h : ℕ) : Option (Fin d × Fin d) :=
    if hh : 2*h+1 < d then some (⟨2*h,by omega⟩,⟨2*h+1,hh⟩) else none
  have grow (k : ℕ) (le : 2*k ≤ d) :
      (((List.range k).filterMap g).flatMap fun a => [a.1,a.2]).map Fin.val = List.range (2*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.filterMap_append,List.flatMap_append,List.map_append,ih (by omega)]
      rw [show 2*(k+1) = 2*k+1+1 by omega,List.range_succ,List.range_succ]
      simp [g,show 2*k+1 < d by omega]
  have eq : 2*(d/2) = d := by obtain ⟨n,hn⟩ := even; omega
  have all := grow (d/2) eq.le; rw [eq] at all
  have same : (List.finRange d).map Fin.val = List.range d := by ext; simp
  have ans : ((initPairs d).flatMap fun a => [a.1,a.2]) = List.finRange d :=
    List.map_injective_iff.mpr Fin.val_injective (all.trans same.symm)
  unfold IsPairing; rw [ans]

abbrev program (x : ChunkIO d) := chunkProg d .init x
abbrev answer (d : ℕ) : ChunkIO d := (.none,initPairs d)
private def afterSet (d : ℕ) : RunState d (Store d) := ⟨⟨Store.fresh (answer d),0,0⟩,[.code .done],none⟩
private def last (d : ℕ) : RunState d (Store d) := {afterSet d with main := []}

variable {x : ChunkIO d} {c z : LConfig (program x)}
private def Shape (c : LConfig (program x)) := c.status = .asleep ∨ c.status = .running (program x).init ∨
  c.status = .running (afterSet d) ∨ c.status = .running (last d) ∨ c.status = .completed (answer d)

private theorem localFacts (hc : LReach (program x) c) : Shape c ∧ c.sent = 0 ∧ c.consumed = 0 ∧ c.obs = 0 := by
  induction hc with
  | refl => exact ⟨Or.inl rfl,rfl,rfl,rfl⟩
  | @tail c z prev st ih =>
    obtain ⟨shape,s,r,o⟩ := ih
    cases st with
    | wake => exact ⟨Or.inr (Or.inl rfl),s,r,o⟩
    | deliver => exact ⟨shape,s,r,o⟩
    | op _ op =>
      rw [LConfig.opStep] at op
      rcases shape with e|e|e|e|e <;> rw [e] at op
      · contradiction
      · change some _ = some z at op; cases Option.some.inj op; exact ⟨Or.inr (Or.inr (Or.inl rfl)),s,r,o⟩
      · change some _ = some z at op; cases Option.some.inj op; exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),s,r,o⟩
      · change some _ = some z at op; cases Option.some.inj op; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))),s,r,o⟩
      · contradiction

theorem conditions (x : ChunkIO d) : LocalCond1 (program x) ∧ LocalCond2 (program x) 0 ∧ LocalCond3 (program x) := by
  refine ⟨?_,?_,?_⟩
  · intro c hc _; obtain ⟨_,s,r,_⟩ := localFacts hc; rw [s,r]
  · intro c hc i; obtain ⟨_,s,r,_⟩ := localFacts hc
    refine ⟨fun _ => by rw [s,r]; rfl,?_⟩
    intro _ z path _ _
    have h := (localFacts (hc.trans path)).1
    rcases h with e|e|e|e|e <;> rw [LConfig.Touches,e] <;> exact id
  · intro c hc i; exact ⟨c,.refl,by rw [(localFacts hc).2.2.2]; exact Nat.zero_le _⟩

private theorem returns {f : Hist (program x)} (run : Execution f) (u) (obs)
    (h : Shape (f u obs)) (awake : (f u obs).status ≠ .asleep) : ∃ t a, (f t a).status = .completed (answer d) := by
  have endAt (t a) (hs : (f t a).status = .running (last d)) : ∃ t a, (f t a).status = .completed (answer d) := by
    obtain ⟨b,op⟩ := run.go t a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at op; exact ⟨t+1,b,congrArg LConfig.status (Option.some.inj op).symm⟩
  have setAt (t a) (hs : (f t a).status = .running (afterSet d)) : ∃ t a, (f t a).status = .completed (answer d) := by
    obtain ⟨b,op⟩ := run.go t a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at op; exact endAt (t+1) b (congrArg LConfig.status (Option.some.inj op).symm)
  rcases h with e|e|e|e|e
  · contradiction
  · obtain ⟨b,op⟩ := run.go u obs (by rw [LConfig.enabled,e]; rfl)
    rw [LConfig.opStep,e] at op; exact setAt (u+1) b (congrArg LConfig.status (Option.some.inj op).symm)
  · exact setAt _ _ e
  · exact endAt _ _ e
  · exact ⟨u,obs,e⟩

variable {G : Network} (ids : G.V → ℕ)

theorem outputs (ρ : Run ((roundAlg G ids 0).progs (dummyInput G)) (stdTag _)) (fair : IsFair ρ) :
    ρ.Outputs (fun v => answer (G.deg v)) := by
  intro v; obtain ⟨u,awake⟩ := fair.1 v
  obtain ⟨a,reach⟩ := reachable ρ u v
  have ex : Execution (P := program (dummyInput G v)) (fun t b => view (ρ.cfg t) v b) := execution ρ fair v
  obtain ⟨t,b,h⟩ := returns ex u a (localFacts reach).1 awake
  exact ⟨t,h⟩

theorem valid (g : G.IsEulerian) : ValidConfig G ids 1 (fun v => answer (G.deg v)) :=
  ⟨fun v => pairing (g.1 v),fun p => ⟨p,.refl _,Nat.succ_le_succ (Nat.zero_le _)⟩,fun _ => rfl⟩

theorem composable (G : Network) (ids : G.V → ℕ) : IsComposable (roundAlg G ids 0) {dummyInput G} := by
  refine fromConditions _ _ ?_ 0 (fun x _ v => (conditions (x v)).1) (fun x _ v => (conditions (x v)).2.1)
    (fun x _ v => (conditions (x v)).2.2)
  intro x hx; have eq : x = dummyInput G := hx; subst x
  exact fun ρ fair v => ⟨_,outputs ids ρ fair v⟩

end EulerianLE.RoundZero

namespace EulerianLE.RoundHistory
variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tag : Tag P}
    {ρ : Run P tag}

theorem unique {v} {a b : Out v} (ha : ρ.CompletesWith v a) (hb : ρ.CompletesWith v b) : a = b := by
  obtain ⟨i,hi⟩ := ha; obtain ⟨j,hj⟩ := hb
  have same := (QuietExit.frozen ρ (le_max_left i j) hi).1.symm.trans (QuietExit.frozen ρ (le_max_right i j) hj).1
  exact Status.completed.inj same

theorem tuple {a b} (ha : ρ.Outputs a) (hb : ρ.Outputs b) : a = b := funext fun v => unique (ha v) (hb v)

theorem persists {v} {t u} (le : t ≤ u) (done : ((ρ.cfg t).status v).isDone = true) :
    ((ρ.cfg u).status v).isDone = true := by
  cases e : (ρ.cfg t).status v with
  | completed o => rw [(QuietExit.frozen ρ le e).1]; rfl
  | _ => rw [e] at done; contradiction

theorem prior {v} {u} (done : ((ρ.cfg u).status v).isDone = true) : ∃ t < u, ρ.CompletesAt v t := by
  induction u with
  | zero => rw [ρ.start] at done; contradiction
  | succ u ih =>
    cases e : ((ρ.cfg u).status v).isDone with
    | false => exact ⟨u,Nat.lt_succ_self _,e,done⟩
    | true => obtain ⟨t,lt,hit⟩ := ih e; exact ⟨t,by omega,hit⟩

def Last (ρ : Run P tag) (ℓ : G.V) := ∀ t, ((ρ.cfg t).status ℓ).isDone = true → ∀ v, ((ρ.cfg t).status v).isDone = true

theorem lastOfStrict {ℓ} (all : ∀ v, ∃ o, ρ.CompletesWith v o)
    (strict : ∀ v, v ≠ ℓ → ∀ a b, ρ.CompletesAt v a → ρ.CompletesAt ℓ b → a < b) : Last ρ ℓ := by
  intro t done v; by_cases e : v = ℓ
  · exact e.symm ▸ done
  obtain ⟨_,u,hu⟩ := all v
  obtain ⟨a,_,ha⟩ := prior (ρ := ρ) (v := v) (u := u) (by rw [hu]; rfl)
  obtain ⟨b,lt,hb⟩ := prior done
  have := strict v e a b ha hb
  exact persists (by omega) ha.2

private theorem completedBy {c z : Config G P} (e : Event G) (h : c.step tag e = some z)
    (v : G.V) (no : (c.status v).isDone = false) (yes : (z.status v).isDone = true) : e = .op v := by
  by_cases ne : v = LocalHistory.site e
  · subst v; cases e with
    | op => rfl
    | wake v =>
      change (z.status v).isDone = true at yes
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; simp [Status.isDone] at yes)
    | deliver p =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; rw [no] at yes; contradiction)
  · have eq := congrArg LConfig.status (LocalHistory.away e h v ne 0)
    change z.status v = c.status v at eq
    rw [eq,no] at yes; contradiction

private theorem lone {t} {v} (hit : ρ.CompletesAt v t) : ρ.ev t = some (.op v) := by
  obtain ⟨no,yes⟩ := hit; have h := ρ.next t
  cases e : ρ.ev t with
  | none => rw [e] at h; rw [h.1,no] at yes; contradiction
  | some ev => rw [e] at h; exact congrArg some (completedBy ev h v no yes)

theorem strict {ℓ} (last : Last ρ ℓ) (v) (ne : v ≠ ℓ) (a b) (ha : ρ.CompletesAt v a) (hb : ρ.CompletesAt ℓ b) : a < b := by
  have done := last _ hb.2 v
  by_contra! le; rcases le.eq_or_lt with rfl|lt
  · have eq := (lone ha).symm.trans (lone hb); cases eq; contradiction
  · have yes := persists (show b+1 ≤ a from lt) done; rw [ha.1] at yes; contradiction

variable {I O Z : G.V → Type} {A : Algorithm G.V G.deg I O} {B : Algorithm G.V G.deg O Z}
    {x : ∀ v, I v} {S : Set (∀ v, I v)}

/-- One common suffix clock for all vertices is essential for the strict-last claim. -/
theorem phases (comp : IsComposable A S) (hx : x ∈ S) (σ : Run ((A.comp B).progs x) (stdTag _)) (fair : IsFair σ) :
    ∃ (α : Run (A.progs x) (stdTag _)) (y : ∀ v, O v) (β : Run (B.progs y) (stdTag _)),
      IsFair α ∧ α.Outputs y ∧ IsFair β ∧
      (∀ t, ∃ n, ∀ v, Projected.Agrees ((σ.cfg t).status v) ((α.cfg n).status v)) ∧
      (∀ t, ∃ n, ∀ v, projB ((σ.cfg t).status v) = liftB (τ := fun o => (B v o).State) (y v) ((β.cfg n).status v)) ∧
      (∀ n, ∃ t, ∀ v, projB ((σ.cfg t).status v) = liftB (τ := fun o => (B v o).State) (y v) ((β.cfg n).status v)) := by
  let τ := RunRetag.run σ (compTag A B x)
  have ft : IsFair τ := RunRetag.fair σ _ fair
  obtain ⟨α,y,af,out,forward,back⟩ := ComposableA.existsRun comp hx τ ft
  have pa := PureA.ofComposable comp hx τ ft; have pb := PureB.ofComposable comp hx τ ft
  have agree : ProjectB.InputsAgree τ y := fun _ _ _ _ hs => ComposableA.handoffOutput out forward hs
  have past := ComposableA.eventuallyPastA out back
  let β := ProjectB.standalone pa pb agree past ft
  have st (t) : (τ.cfg t).status = (σ.cfg t).status := RunRetag.status σ _ _
  refine ⟨α,y,β,af,out,ProjectB.standFair pa pb agree past ft,?_,?_,?_⟩
  · intro t; obtain ⟨n,h⟩ := forward t; rw [←st t]; exact ⟨n,h.status⟩
  · intro t; obtain ⟨n,_,l,r⟩ := PulseProjection.cover (ProjectB.events τ) (n := 0) (t := t) (Nat.zero_le _)
    have eq : ProjectB.simulate τ y t = β.cfg n := PulseProjection.inBlock _ _ (by
      intro k h; unfold ProjectB.events at h; simp [ProjectB.simulate,h]) l r
    refine ⟨n,?_⟩; rw [←st t,←eq]; exact (ProjectB.replay pa pb agree t).1.status
  · intro n; refine ⟨PulseProjection.start (ProjectB.events τ) n,?_⟩
    rw [←st]; exact (ProjectB.replay pa pb agree _).1.status

end EulerianLE.RoundHistory

namespace EulerianLE.RoundHistory
variable {G : Network} {I O Z : G.V → Type} {A : Algorithm G.V G.deg I O} {B : Algorithm G.V G.deg O Z}
    {x : ∀ v, I v} {S : Set (∀ v, I v)}

private theorem completed {σ O₁ Out : Type} {τ : O₁ → Type} {s : Status (σ ⊕ Σ o, τ o) Out}
    {y} {z : Status (τ y) Out} (eq : projB s = liftB y z) :
    s.isDone = z.isDone ∧ ∀ o, s = .completed o ↔ z = .completed o := by
  cases s with
  | running st => cases st <;> cases z <;> simp_all [projB,liftB,Status.isDone]
  | _ => cases z <;> simp_all [projB,liftB,Status.isDone]

theorem suffix (comp : IsComposable A S) (hx : x ∈ S) (σ : Run ((A.comp B).progs x) (stdTag _)) (fair : IsFair σ) :
    ∃ (α : Run (A.progs x) (stdTag _)) (y : ∀ v, O v) (β : Run (B.progs y) (stdTag _)),
      IsFair α ∧ α.Outputs y ∧ IsFair β ∧
      (∀ z, β.Outputs z → σ.Outputs z) ∧ (∀ ℓ, Last β ℓ → Last σ ℓ) := by
  obtain ⟨α,y,β,af,out,bf,_,fwd,back⟩ := phases comp hx σ fair
  refine ⟨α,y,β,af,out,bf,?_,?_⟩
  · intro z done v; obtain ⟨n,hn⟩ := done v; obtain ⟨t,ht⟩ := back n
    exact ⟨t,((completed (ht v)).2 _).mpr hn⟩
  · intro ℓ last t yes v; obtain ⟨n,hn⟩ := fwd t
    exact (completed (hn v)).1.trans (last n ((completed (hn ℓ)).1.symm.trans yes) v)

variable {ids : G.V → ℕ}

theorem high (g : G.IsEulerian) (ids : G.V → ℕ) : ∃ v, ids v = IDmax G ids := by
  obtain ⟨p⟩ := g.2.1
  obtain ⟨v,_,eq⟩ := Finset.exists_mem_eq_sup (s := Finset.univ) ⟨p.1,Finset.mem_univ _⟩ ids
  exact ⟨v,eq.symm⟩

def ValidPrefix (G : Network) (ids : G.V → ℕ) (s : ℕ) :=
  IsComposable (roundsAlg G ids s) {dummyInput G} ∧
  ∀ α : Run ((roundsAlg G ids s).progs (dummyInput G)) (stdTag _), IsFair α →
    ∀ y, α.Outputs y → ValidConfig G ids (s+1) y

theorem append (g : G.IsEulerian) (inj : Function.Injective ids) {s} (le : s ≤ IDmax G ids)
    (prev : ValidPrefix G ids s) : IsComposable (roundsAlg G ids (s+1)) {dummyInput G} := by
  have comp := (RoundTwelve.finish G g ids inj (s+1) (by omega) (by omega)).1
  change IsComposable ((roundsAlg G ids s).comp (roundAlg G ids (s+1))) _
  apply CompositionClosure.closure prev.1 _ comp
  intro x hx; have eq : x = dummyInput G := hx; subst x; exact prev.2

theorem prefixes (g : G.IsEulerian) (inj : Function.Injective ids) (s) (le : s ≤ IDmax G ids) : ValidPrefix G ids s := by
  induction s with
  | zero =>
    refine ⟨RoundZero.composable G ids,?_⟩; intro α fair y out
    rw [tuple out (RoundZero.outputs ids α fair)]; exact RoundZero.valid ids g
  | succ s ih =>
    have prev := ih (by omega)
    refine ⟨append g inj (by omega) prev,?_⟩; intro σ fair y done
    obtain ⟨α,x,β,af,out,bf,pass,_⟩ := suffix (B := roundAlg G ids (s+1)) prev.1 (x := dummyInput G) rfl σ fair
    obtain ⟨z,output,next,_⟩ := RoundTwelve.progress g inj (by omega) (prev.2 α af x out) β bf
    obtain ⟨v,eq⟩ := high g ids
    rw [tuple done (pass z output)]; exact next ⟨v,by omega⟩

theorem election (g : G.IsEulerian) (inj : Function.Injective ids)
    (σ : Run ((roundsAlg G ids (IDmax G ids+1)).progs (dummyInput G)) (stdTag _)) (fair : IsFair σ) :
    ∃ y ℓ, σ.Outputs y ∧ ids ℓ = IDmax G ids ∧ SuccessfulWith G y ℓ ∧ Last σ ℓ := by
  have prev := prefixes g inj _ le_rfl
  obtain ⟨α,x,β,af,out,bf,pass,lift⟩ := suffix (B := roundAlg G ids (IDmax G ids+1)) prev.1 (x := dummyInput G) rfl σ fair
  obtain ⟨y,done,_,last⟩ := RoundTwelve.progress g inj (by omega) (prev.2 α af x out) β bf
  have small (v) : ids v < IDmax G ids + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := ids) (Finset.mem_univ v))
  obtain ⟨ℓ,top,win,order⟩ := last small
  exact ⟨y,ℓ,pass y done,Nat.succ.inj top,win,lift ℓ (lastOfStrict (fun v => ⟨_,done v⟩) order)⟩

end EulerianLE.RoundHistory

namespace EulerianLE.Stretch
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}

/-- At a missing or illegal request, choose any legal move. This also gives
an extension when a projected history has no more prescribed events. -/
private def Next (tag : Tag P) (c : Config G P) (e : Option (Event G)) (z : Config G P) : Prop :=
  match e with
  | none => z = c ∧ ∀ a, c.step tag a = none
  | some a => c.step tag a = some z

private theorem pick (tag : Tag P) (c : Config G P) (wish : Option (Event G)) :
    ∃ u : Option (Event G) × Config G P, Next tag c u.1 u.2 ∧
      ∀ e z, wish = some e → c.step tag e = some z → u = (some e,z) := by
  classical
  by_cases legal : ∃ e z, wish = some e ∧ c.step tag e = some z
  · obtain ⟨e,z,rfl,hz⟩ := legal
    exact ⟨(some e,z),hz,by intro a b eq hit; cases eq; rw [hz] at hit; cases hit; rfl⟩
  have empty : ∀ e z, wish = some e → c.step tag e = some z → False := fun e z h k => legal ⟨e,z,h,k⟩
  by_cases ex : ∃ e z, c.step tag e = some z
  · obtain ⟨e,z,hz⟩ := ex; exact ⟨(some e,z),hz,fun a b h k => (empty a b h k).elim⟩
  · refine ⟨(none,c),⟨rfl,?_⟩,fun a b h k => (empty a b h k).elim⟩
    intro e; cases h : c.step tag e with
    | none => rfl
    | some z => exact (ex ⟨e,z,h⟩).elim

theorem drive (tag : Tag P) (wish : ℕ → Option (Event G)) : ∃ σ : Run P tag,
    ∀ t e z, wish t = some e → (σ.cfg t).step tag e = some z → σ.ev t = some e ∧ σ.cfg (t+1) = z := by
  choose f hf using pick tag
  let c : ℕ → Config G P := Nat.rec (Config.init _) fun n a => (f a (wish n)).2
  let ev (n) := (f (c n) (wish n)).1
  have next (n) : Next tag (c n) (ev n) (c (n+1)) := (hf _ _).1
  let σ : Run P tag := ⟨c,ev,rfl,by intro n; have h := next n; cases e : ev n <;> simpa only [Next,e] using h⟩
  refine ⟨σ,?_⟩; intro t e z request legal
  have eq := (hf (c t) (wish t)).2 e z request legal
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

def clock (E : ℕ → Option (Event G)) : ℕ → ℕ
  | 0 => 0
  | t+1 => clock E t + if (E t).isSome then 1 else 0

theorem mono (E : ℕ → Option (Event G)) : Monotone (clock E) := monotone_nat_of_le_succ fun t => by
  rw [clock]; exact Nat.le_add_right _ _

/-- Embed even a prematurely stopped projection in one maximal run. For a
retained step the clock advances exactly one; otherwise it stays put. -/
theorem extend {E : ℕ → Option (Event G)} {c : ℕ → Config G P} (ok : RetagStream.Valid E c tag) :
    ∃ σ : Run P tag, (∀ t, σ.cfg (clock E t) = c t) ∧ ∀ t e, E t = some e → σ.ev (clock E t) = some e := by
  classical
  have choose (n) : ∃ q : Option (Event G), ∀ t e, clock E t = n → E t = some e → q = some e := by
    by_cases ex : ∃ t e, clock E t = n ∧ E t = some e
    · obtain ⟨t,e,eq,he⟩ := ex
      refine ⟨some e,?_⟩; intro u d hu hd
      rcases lt_trichotomy t u with lt|rfl|gt
      · have h := mono E (show t+1 ≤ u from lt); simp [clock,he,eq,hu] at h
      · exact he.symm.trans hd
      · have h := mono E (show u+1 ≤ t from gt); simp [clock,hd,eq,hu] at h
    · exact ⟨none,fun t e ht he => (ex ⟨t,e,ht,he⟩).elim⟩
  choose wish req using choose
  obtain ⟨σ,go⟩ := drive tag wish
  have aligned (t) : σ.cfg (clock E t) = c t := by
    induction t with
    | zero => exact σ.start.trans ok.start.symm
    | succ t ih =>
      cases e : E t with
      | none => simpa only [clock,e,Option.isSome_none,Bool.false_eq_true,if_false,Nat.add_zero,ok.still t e] using ih
      | some a =>
        have hit := go _ a (c (t+1)) (req _ t a rfl e) (by rw [ih]; exact ok.move t a e)
        simpa [clock,e] using hit.2
  exact ⟨σ,aligned,fun t e he => (go _ e (c (t+1)) (req _ t e rfl he) (by rw [aligned]; exact ok.move t e he)).1⟩

def Ends (P : ∀ v, NodeProg (G.deg v) (O v)) := ∀ σ : Run P (stdTag _), ∃ n, ∀ u, n ≤ u → σ.ev u = none

theorem projected {E : ℕ → Option (Event G)} {c : ℕ → Config G P} (stop : Ends P)
    (ok : RetagStream.Valid E c (stdTag _)) : ∃ n, ∀ u, n ≤ u → E u = none := by
  classical
  obtain ⟨σ,_,ev⟩ := extend ok; obtain ⟨n,empty⟩ := stop σ
  by_contra! always
  have unbounded (k : ℕ) : ∃ t, k ≤ clock E t := by
    induction k with
    | zero => exact ⟨0,le_rfl⟩
    | succ k ih =>
      obtain ⟨t,le⟩ := ih; obtain ⟨u,tu,hit⟩ := always t
      have h := le.trans (mono E tu)
      refine ⟨u+1,?_⟩; cases e : E u with
      | none => contradiction
      | some _ => simpa [clock,e] using Nat.succ_le_succ h
  obtain ⟨t,le⟩ := unbounded n; obtain ⟨u,tu,hit⟩ := always t
  cases e : E u with
  | none => contradiction
  | some a => have h := ev u a e; rw [empty _ (le.trans (mono E tu))] at h; contradiction

end EulerianLE.Stretch

namespace EulerianLE.Stretch
open LocalHistory
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}

def Stops {d : ℕ} {Z : Type} (A : NodeProg d Z) := ∀ c, LReach A c →
  ∃ z, Relation.ReflTransGen (LStep A) c z ∧ z.enabled = false

private theorem burst (ρ : Run P tag) (v) (finite : Stops (P v)) (u) :
    ∃ t, u ≤ t ∧ (ρ.cfg t).enabled v = false := by
  by_contra! on
  obtain ⟨a,reach⟩ := reachable ρ u v
  obtain ⟨z,path,off⟩ := finite _ reach
  have follows : ∃ t b, u ≤ t ∧ view (ρ.cfg t) v b = z := by
    clear off
    induction path with
    | refl => exact ⟨u,a,le_rfl,rfl⟩
    | @tail c z _ st ih =>
      obtain ⟨t,b,le,rfl⟩ := ih
      have active : (ρ.cfg t).enabled v = true := by simpa using on t le
      have here := (LocalHistory.viewEnabled (ρ.cfg t) v b).trans active
      cases st with
      | wake eq => simp [LConfig.enabled,eq] at here
      | deliver _ hd => rw [hd] at here; contradiction
      | op _ op =>
        have h := ρ.next t; rw [SchedulerGate.nextOp ρ t v active] at h
        obtain ⟨d,eq⟩ := PairProjection.operation v h b
        exact ⟨t+1,d,by omega,Option.some.inj (eq.symm.trans op)⟩
  obtain ⟨t,b,le,rfl⟩ := follows
  rw [LocalHistory.viewEnabled] at off; exact on t le off

private theorem noWakes (ρ : Run P tag) (v) : ∃ t, ∀ u, t ≤ u → ρ.ev u ≠ some (.wake v) := by
  by_cases ex : ∃ t, ρ.ev t = some (.wake v)
  · obtain ⟨t,ht⟩ := ex; refine ⟨t+1,?_⟩; intro u le hu
    have h := ρ.next u; rw [hu] at h
    have asleep : (ρ.cfg u).status v = .asleep := by
      cases e : (ρ.cfg u).status v <;> first | rfl | simp [Config.step,e] at h
    exact (FairFIFO.asleepIff ρ u v).mp asleep t le ht
  · exact ⟨0,fun u _ hu => ex ⟨u,hu⟩⟩

private theorem noDeliveries (ρ : Run P tag) (p : G.Port) (d : ℕ) (cap : ∀ t, (ρ.cfg t).sent (G.link p) ≤ d) :
    ∃ t, ∀ u, t ≤ u → ρ.ev u ≠ some (.deliver p) := by
  classical
  have bound (t) : (ρ.cfg t).delivered p ≤ d := by have := TrailWire.wire ρ p t; specialize cap t; omega
  have ex : ∃ k, ∃ t, d - (ρ.cfg t).delivered p = k := ⟨_,0,rfl⟩
  obtain ⟨t,eq⟩ := Nat.find_spec ex
  refine ⟨t,?_⟩; intro u le hit
  have lt : (ρ.cfg t).delivered p < (ρ.cfg (u+1)).delivered p := (TrailWire.mono ρ p le).trans_lt ((TrailWire.lag ρ p u).2.2 hit)
  exact Nat.find_min ex (show d - (ρ.cfg (u+1)).delivered p < Nat.find ex by have := bound (u+1); omega) ⟨u+1,rfl⟩

theorem ends (d : ℕ) (cap : ∀ v, LocalCond2 (P v) d) (finite : ∀ v, Stops (P v)) : Ends P := by
  intro ρ
  have upper (t) (p : G.Port) : (ρ.cfg t).sent p ≤ d := by
    obtain ⟨a,h⟩ := reachable ρ t p.1
    exact (Nat.le_add_right _ _).trans (localPortCap (cap p.1) h p.2)
  choose w hw using noWakes ρ
  choose a ha using fun p => noDeliveries ρ p d (fun t => upper t _)
  let T := max (Finset.univ.sup w) (Finset.univ.sup a)
  have onlyOps (t) (le : T ≤ t) : ρ.ev t = none ∨ ∃ v, ρ.ev t = some (.op v) := by
    cases e : ρ.ev t with
    | none => exact Or.inl rfl
    | some act => cases act with
      | op v => exact Or.inr ⟨v,rfl⟩
      | wake v => exact (hw v t ((Finset.le_sup (f := w) (Finset.mem_univ v)).trans ((le_max_left _ _).trans le)) e).elim
      | deliver p => exact (ha p t ((Finset.le_sup (f := a) (Finset.mem_univ p)).trans ((le_max_right _ _).trans le)) e).elim
  have sleeps (v) : ∃ t, ∀ u, t ≤ u → ρ.ev u ≠ some (.op v) := by
    obtain ⟨t,le,off⟩ := burst ρ v (finite v) T
    have later (u) (tu : t ≤ u) : (ρ.cfg u).enabled v = false := by
      induction u,tu using Nat.le_induction with
      | base => exact off
      | succ u tu ih =>
        have h := ρ.next u
        rcases onlyOps u (le.trans tu) with e|⟨q,e⟩
        · rw [e] at h; rwa [h.1]
        · rw [e] at h
          by_cases eq : v = q
          · subst q; rw [←SchedulerGate.opPossible (tag := stdTag _),h] at ih; contradiction
          · have same := congrArg LConfig.enabled (away (.op q) h v eq 0)
            rw [LocalHistory.viewEnabled,LocalHistory.viewEnabled] at same; exact same.trans ih
    refine ⟨t,?_⟩; intro u tu e; have h := ρ.next u; rw [e] at h
    have no := later u tu; rw [←SchedulerGate.opPossible (tag := stdTag _),h] at no; contradiction
  choose f hf using sleeps
  refine ⟨max T (Finset.univ.sup f),?_⟩; intro u hi
  exact (onlyOps u ((le_max_left _ _).trans hi)).resolve_right fun ⟨v,hv⟩ =>
    hf v u ((Finset.le_sup (f := f) (Finset.mem_univ v)).trans ((le_max_right _ _).trans hi)) hv

end EulerianLE.Stretch

namespace EulerianLE.Stretch
variable {d : ℕ} {Z : Type} {P : NodeProg d Z} {c z : LConfig P}

def CanStop (c : LConfig P) := ∃ z, Relation.ReflTransGen (LStep P) c z ∧ z.enabled = false

theorem off (h : c.enabled = false) : CanStop c := ⟨_,.refl,h⟩

theorem finished (h : ∃ z, Relation.ReflTransGen (LStep P) c z ∧ z.status.isDone = true) : CanStop c := by
  obtain ⟨z,path,done⟩ := h; refine ⟨z,path,?_⟩
  cases e : z.status <;> simp [LConfig.enabled,e,Status.isDone] at done ⊢

theorem ahead (f : ∀ z, c.opStep = some z → CanStop z) : CanStop c := by
  cases e : c.opStep with
  | some z => obtain ⟨y,p,ok⟩ := f _ e; exact ⟨y,p.head (.op _ _ e),ok⟩
  | none =>
    apply off; cases hs : c.status with
    | asleep | completed => simp [LConfig.enabled,hs]
    | running s =>
      cases hi : P.step s with
      | send | complete | tau => simp [LConfig.opStep,hs,hi] at e
      | test gs fl sc =>
        cases hf : fireFrom c.queue gs 0 with
        | none => cases fl <;> simp [LConfig.opStep,hs,hi,hf,LConfig.enabled] at e ⊢
        | some a => obtain ⟨n,g,p⟩ := a; cases ht : g.take <;> simp [LConfig.opStep,hs,hi,hf,ht] at e

theorem internal {s s'} (hs : c.status = .running s) (step : P.step s = .tau s')
    (next : CanStop {c with status := .running s'}) : CanStop c := by
  apply ahead; intro z op; simp only [LConfig.opStep,hs,step,Option.some.injEq] at op; exact op ▸ next

theorem exits {s o} (hs : c.status = .running s) (step : P.step s = .complete o) : CanStop c := by
  exact finished ⟨{c with status := .completed o},.single (.op _ _ (by simp [LConfig.opStep,hs,step])),rfl⟩

end EulerianLE.Stretch

namespace EulerianLE.CountingChunk
open Stretch
variable {d : ℕ} {x : ChunkIO d}

private theorem joined {c : LConfig (Prog x)} {ctx} (hs : c.status = .running ⟨ctx,[.code .done],none⟩) : CanStop c :=
  internal hs rfl (exits rfl rfl)

private theorem drainPar {c : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls) : CanStop c := by
  generalize eq : remaining ls = n at *
  induction n using Nat.strong_induction_on generalizing c ctx bs ls with
  | h n ih =>
    apply ahead; intro z step
    cases parStep hs tr ct step with
    | joined _ hz _ => exact joined hz
    | parallel _ _ ls' hz tr' lt ct' => exact ih (remaining ls') (by omega) hz tr' ct' rfl

theorem stops (x : ChunkIO d) : Stops (Prog x) := by
  intro c reach
  cases invariant reach with
  | asleep hs _ | completed _ hs _ => exact off (by rw [LConfig.enabled,hs])
  | join _ hs _ => exact joined hs
  | finish _ hs _ => exact exits hs rfl
  | par _ _ _ hs tr ct => exact drainPar hs tr ct
  | spawn _ hs ct => exact internal hs rfl (drainPar rfl initialTracks ct)
  | reset _ hs ct => exact internal hs rfl (internal rfl rfl (drainPar rfl initialTracks ct))
  | start hs ct => exact internal hs rfl (internal rfl rfl (internal rfl rfl (drainPar rfl initialTracks ct)))

end EulerianLE.CountingChunk

namespace EulerianLE.RoundZero
open Stretch
variable {d : ℕ}

theorem stops (x : ChunkIO d) : Stops (program x) := by
  intro c reach
  rcases (localFacts reach).1 with e|e|e|e|e
  · exact off (by rw [LConfig.enabled,e])
  · exact internal e rfl (internal rfl rfl (exits rfl rfl))
  · exact internal e rfl (exits rfl rfl)
  · exact exits e rfl
  · exact off (by rw [LConfig.enabled,e])

end EulerianLE.RoundZero

namespace EulerianLE.Stretch
open LocalCertificate
variable {d : ℕ}

theorem chunkStops (r id) (x : ChunkIO d) (hp : IsPairing x.2) : Stops (chunkProg d (chunkKind r id) x) := by
  cases chunkKind r id with
  | init => exact RoundZero.stops x
  | counting => exact CountingChunk.stops x
  | relay => exact fun _ reach => finished (RelayLedger.canFinish hp reach)
  | check =>
    intro c reach
    cases LocalCertificate.invariant (CheckChunk.checkTree x hp) reach with
    | asleep hs _ | done hs _ _ => exact off (by rw [LConfig.enabled,hs])
    | run hs tree => exact finished (treeFinish tree c hs rfl rfl)

end EulerianLE.Stretch

namespace EulerianLE.FiniteScheduler
variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable (tag : Tag P)

private abbrev Move (c : Config G P) := {p : Event G × Config G P // c.step tag p.1 = some p.2}
private noncomputable def chooseMove (c : Config G P) : Option (Move tag c) := by
  classical
  exact if h : Nonempty (Move tag c) then some (Classical.choice h) else none
private noncomputable def states : ℕ → Config G P
  | 0 => Config.init _
  | n+1 => ((chooseMove tag (states n)).map fun e => e.val.2).getD (states n)

/-- The scheduler always takes a legal event if one exists. This construction
alone makes no claim of fairness on machines with infinite executions. -/
noncomputable def maximal : Run P tag where
  cfg := states tag
  ev n := (chooseMove tag (states tag n)).map fun e => e.val.1
  start := rfl
  next n := by
    cases h : chooseMove tag (states tag n) with
    | none => refine ⟨by simp [states,h],?_⟩; intro e
              cases hs : (states tag n).step tag e with
              | none => rfl
              | some z => have ex : Nonempty (Move tag (states tag n)) := ⟨⟨(e,z),hs⟩⟩
                          simp [chooseMove,ex] at h
    | some p => simpa [states,h] using p.property

variable {tag} (ρ : Run P tag)

def Decreases (tag : Tag P) (μ : Config G P → ℕ) := ∀ (c : Config G P) (e : Event G) (z : Config G P), c.step tag e = some z → μ z < μ c

theorem hitsIdle {μ} (rank : Decreases tag μ) (t : ℕ) : ∃ u, t ≤ u ∧ ρ.ev u = none := by
  classical
  have ex : ∃ k, ∃ u, t ≤ u ∧ μ (ρ.cfg u) = k := ⟨_,t,le_rfl,rfl⟩
  obtain ⟨u,hu,hk⟩ := Nat.find_spec ex
  refine ⟨u,hu,?_⟩; cases he : ρ.ev u with
  | none => rfl
  | some e => have leg := ρ.next u; rw [he] at leg; have lt := rank _ e _ leg
              exact False.elim ((Nat.find_min ex (lt.trans_le hk.le)) ⟨u+1,by omega,rfl⟩)

private theorem idleFacts {c : Config G P} (idle : ∀ e, c.step tag e = none) :
    (∀ v, c.status v ≠ .asleep) ∧ ∀ p, c.transit p = [] := by
  have quiet : c.Quiet := by
    intro v; have op := SchedulerGate.opPossible (tag := tag) (c := c) v
    simpa [idle] using op.symm
  constructor
  · intro v hs; have h := idle (.wake v); simp [Config.step,hs,quiet] at h
  · intro p; have h := idle (.deliver p); cases ht : c.transit p <;> simp_all [Config.step]

open BufferEffect in
private theorem persists {t p} (pending : (ρ.cfg t).transit p ≠ []) (other : ρ.ev t ≠ some (.deliver p)) : (ρ.cfg (t+1)).transit p ≠ [] := by
  have h := congrArg (fun b : Buffers G => b.flight p) (BufferEffect.next ρ t)
  change (ρ.cfg (t+1)).transit p = _ at h; rw [h]; cases he : ρ.ev t with
  | none => exact pending
  | some e => cases e with
    | wake => exact pending
    | deliver q => have ne : p ≠ q := by rintro rfl; exact other he
                   cases ht : (ρ.cfg t).transit q <;> simpa [effect,applyEffect,buffers,ht,Function.update_of_ne ne] using pending
    | op v => unfold effect; repeat' split
              all_goals first | exact pending | (simp only [applyEffect,buffers,Function.update_apply]; split <;> simp_all)

/-- With a strictly decreasing natural potential, every run is fair. This
uses FIFO persistence: a pending pulse cannot disappear just because some
other port was delivered. It does not assume that blocked nodes completed. -/
theorem fair {μ} (rank : Decreases tag μ) : IsFair ρ := by
  constructor
  · intro v; obtain ⟨u,_,he⟩ := hitsIdle ρ rank 0; have h := ρ.next u; rw [he] at h
    exact ⟨u,(idleFacts h.2).1 v⟩
  · intro t p pending; obtain ⟨u,hu,he⟩ := hitsIdle ρ rank t
    by_contra no
    have survive (k : ℕ) (hk : t ≤ k) : (ρ.cfg k).transit p ≠ [] := by
      induction k,hk using Nat.le_induction with
      | base => exact pending
      | succ n hn ih => exact persists ρ ih (fun ev => no ⟨n,hn,ev⟩)
    have h := ρ.next u; rw [he] at h; exact survive u hu ((idleFacts h.2).2 p)

end EulerianLE.FiniteScheduler

namespace EulerianLE.Stretch
open FiniteScheduler
variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}

theorem fairOfEnds (stop : Ends P) (ρ : Run P (stdTag _)) : IsFair ρ := by
  obtain ⟨n,off⟩ := stop ρ
  constructor
  · intro v; have h := ρ.next n; rw [off n le_rfl] at h
    exact ⟨n,(idleFacts h.2).1 v⟩
  · intro t p pending; by_contra no
    have survive (k : ℕ) (hk : t ≤ k) : (ρ.cfg k).transit p ≠ [] := by
      induction k,hk using Nat.le_induction with
      | base => exact pending
      | succ u hu ih => exact persists ρ ih (fun ev => no ⟨u,hu,ev⟩)
    have h := ρ.next (max t n); rw [off _ (le_max_right _ _)] at h
    exact survive _ (le_max_left _ _) ((idleFacts h.2).2 p)

variable {I X Y : G.V → Type} {A : Algorithm G.V G.deg I X} {B : Algorithm G.V G.deg X Y}
  {x : ∀ v, I v} {S : Set (∀ v, I v)} {T : Set (∀ v, X v)}

def Isolated (A : Algorithm G.V G.deg I X) (S : Set (∀ v, I v)) :=
  ∀ {Y : G.V → Type} (B : Algorithm G.V G.deg X Y) (x), x ∈ S →
    ∀ σ : Run ((A.comp B).progs x) (compTag A B x), PureA σ ∧ PureB σ

structure FiniteOn (A : Algorithm G.V G.deg I X) (S : Set (∀ v, I v)) : Prop where
  halt : ∀ x ∈ S, Ends (A.progs x)
  comp : IsComposable A S
  sep : Isolated A S

variable {σ : Run ((A.comp B).progs x) (compTag A B x)}

theorem firstValid (r : Projected.Replay A B x σ) :
    RetagStream.Valid (Projected.events A B x σ) r.state (stdTag _) := ⟨r.start,r.move,r.silent⟩

theorem secondValid (pa : PureA σ) (pb : PureB σ) {y} (agree : ProjectB.InputsAgree σ y) :
    RetagStream.Valid (ProjectB.events σ) (ProjectB.simulate σ y) (stdTag _) where
  start := rfl
  move t := (ProjectB.replay pa pb agree t).2
  still t h := by unfold ProjectB.events at h; simp [ProjectB.simulate,h]

/-- Prefix isolation does not rely on any progress in the continuation. -/
theorem isolate (d : ℕ) (halt : ∀ x ∈ S, Ends (A.progs x)) (term : TerminatesOn A S)
    (cond : ∀ x ∈ S, ∀ v, LocalCond1 (A v (x v)) ∧ LocalCond2 (A v (x v)) d ∧ LocalCond3 (A v (x v))) : Isolated A S := by
  intro Y B x hx σ
  have pa : PureA σ := fun t v _ => PhaseSeparation.noBObservedInA A B x σ
    (fun i => (cond x hx i).2.1) (fun i => (cond x hx i).2.2) t v
  refine ⟨pa,?_⟩; intro t v bs hb
  let r := Projected.replay pa
  obtain ⟨α,align,_⟩ := extend (firstValid r)
  have hd := (r.matchesAt t).status v; rw [hb] at hd; change (r.state t).status v = .completed bs.1 at hd
  have no (i : Fin (G.deg v)) : Phase.first ∉ (σ.cfg t).queue ⟨v,i⟩ := by
    intro hm; have hot := (r.matchesAt t).retained ⟨v,i⟩ hm
    rw [←align t] at hot hd
    have empty := QuietExit.emptyAfter α (term x hx α (fairOfEnds (halt x hx) α))
      (fun w => (cond x hx w).1) _ ⟨v,i⟩ hd
    simp [empty] at hot
  intro hm; unfold Config.observed at hm; repeat' split at hm
  all_goals first | contradiction | exact no _ (List.mem_of_mem_take hm)

theorem visit (fa : FiniteOn A S) (hx : x ∈ S) (σ : Run ((A.comp B).progs x) (compTag A B x)) :
    ∃ (α : Run (A.progs x) (stdTag _)) (y : ∀ v, X v), IsFair α ∧ α.Outputs y ∧ ProjectB.InputsAgree σ y ∧
      ∀ t, ∃ n, Projected.Matches A B x (σ.cfg t) (α.cfg n) := by
  let r := Projected.replay (fa.sep B x hx σ).1
  obtain ⟨α,align,_⟩ := extend (firstValid r)
  have fair := fairOfEnds (fa.halt _ hx) α
  choose y out using fa.comp.1 x hx α fair
  have fwd (t) : ∃ n, Projected.Matches A B x (σ.cfg t) (α.cfg n) :=
    ⟨_,by rw [align t]; exact r.matchesAt t⟩
  exact ⟨α,y,fair,out,fun _ _ _ _ hs => ComposableA.handoffOutput out fwd hs,fwd⟩

private theorem missing (t) (a : Projected.events A B x σ t = none) (b : ProjectB.events σ t = none) : σ.ev t = none := by
  have leg := σ.next t; unfold Projected.events at a; unfold ProjectB.events at b
  cases he : σ.ev t with
  | none => rfl
  | some e =>
    rw [he] at leg a b
    cases e with
    | wake => contradiction
    | deliver p =>
      cases ht : (σ.cfg t).transit p with
      | nil => simp [Config.step,ht] at leg
      | cons h tail => cases h <;> simp [Projected.keep,ProjectB.keep,ht] at a b
    | op v =>
      cases hs : (σ.cfg t).status v with
      | asleep | completed => simp [Config.step,hs] at leg
      | running st => cases st <;> simp [Projected.keep,ProjectB.keep,hs] at a b

theorem endsComp (fa : FiniteOn A S) (hx : x ∈ S) (fb : FiniteOn B T)
    (pass : ∀ α : Run (A.progs x) (stdTag _), IsFair α → ∀ y, α.Outputs y → y ∈ T) : Ends ((A.comp B).progs x) := by
  intro ρ; let σ := RunRetag.run ρ (compTag A B x)
  obtain ⟨pa,pb⟩ := fa.sep B x hx σ
  obtain ⟨α,y,fair,out,agree,_⟩ := visit fa hx σ
  obtain ⟨t,a⟩ := projected (fa.halt _ hx) (firstValid (Projected.replay pa))
  obtain ⟨u,b⟩ := projected (fb.halt y (pass α fair y out)) (secondValid pa pb agree)
  exact ⟨max t u,fun k le => missing k (a k ((le_max_left _ _).trans le)) (b k ((le_max_right _ _).trans le))⟩

end EulerianLE.Stretch

namespace EulerianLE.Stretch
open CompositionClosure RoundHistory
variable {G : Network} {I X Y : G.V → Type} {A : Algorithm G.V G.deg I X} {B : Algorithm G.V G.deg X Y}
    {S : Set (∀ v, I v)} {T : Set (∀ v, X v)}

theorem join (fa : FiniteOn A S)
    (pass : ∀ x ∈ S, ∀ α : Run (A.progs x) (stdTag _), IsFair α → ∀ y, α.Outputs y → y ∈ T)
    (fb : FiniteOn B T) : FiniteOn (A.comp B) S := by
  refine ⟨fun x hx => endsComp fa hx fb (pass x hx),closure fa.comp pass fb.comp,?_⟩
  intro Z C x hx ρ
  let σ := atA A B C x ρ
  obtain ⟨pa,pb⟩ := fa.sep (B.comp C) x hx σ
  obtain ⟨α,y,af,out,agree,_⟩ := visit fa hx σ
  have ok : RetagStream.Valid (ProjectB.events σ) (suffixState σ y) (compTag B C y) :=
    ⟨rfl,suffixMove pa pb agree,by intro t e; simp only [suffixState,RetagStream.state,e]⟩
  obtain ⟨β,aligned,_⟩ := extend ok
  have both (t) (v) := excludesAt (ρ := ρ) pa pb agree t v ⟨β,_,(aligned t).symm,fb.sep C y (pass _ hx α af y out) β⟩
  exact ⟨fun t v => (both t v).2,fun t v => (both t v).1⟩

variable {ids : G.V → ℕ}

theorem zero (G : Network) (ids : G.V → ℕ) : FiniteOn (roundAlg G ids 0) {dummyInput G} := by
  have halt : ∀ x ∈ ({dummyInput G} : Set (∀ v, CIO G v)), Ends ((roundAlg G ids 0).progs x) :=
    fun x _ => ends 0 (fun v => (RoundZero.conditions (x v)).2.1) (fun v => RoundZero.stops (x v))
  have h := RoundZero.composable G ids
  exact ⟨halt,h,isolate 0 halt h.1 (fun x _ v => RoundZero.conditions (x v))⟩

theorem positive (g : G.IsEulerian) (inj : Function.Injective ids) {r} (pos : 1 ≤ r) (le : r ≤ IDmax G ids+1) :
    FiniteOn (roundAlg G ids r) {x | ValidConfig G ids r x} := by
  have cond (x : ∀ v, CIO G v) (hx : ValidConfig G ids r x) (v) := chunkConditions r pos (ids v) _ (x v) (hx.1 v)
  have halt (x) (hx : ValidConfig G ids r x) : Ends ((roundAlg G ids r).progs x) :=
    ends 4 (fun v => (cond x hx v).2.1) (fun v => chunkStops r (ids v) (x v) (hx.1 v))
  have h := (RoundTwelve.finish G g ids inj r pos le).1
  exact ⟨halt,h,isolate 4 halt h.1 cond⟩

theorem prefixesStop (g : G.IsEulerian) (inj : Function.Injective ids) (s) (le : s ≤ IDmax G ids+1) :
    FiniteOn (roundsAlg G ids s) {dummyInput G} := by
  induction s with
  | zero => exact zero G ids
  | succ s ih =>
    change FiniteOn ((roundsAlg G ids s).comp (roundAlg G ids (s+1))) _
    apply join (ih (by omega)) _ (positive g inj (by omega) le)
    intro x hx; have eq : x = dummyInput G := hx; subst x; exact (prefixes g inj s (by omega)).2

end EulerianLE.Stretch

namespace EulerianLE.Inline
variable {d : ℕ}
abbrev C (d : ℕ) := Code d (Store d)
abbrev Env (d : ℕ) := Ctx d (Store d)
abbrev Stack (d : ℕ) := List (Frame d (Store d))
abbrev State (d : ℕ) := RunState d (Store d)

def Keeps (f : Store d → Store d) := ∀ s, (f s).result = s.result

/-- Only these instructions occur inside loop bodies and parallel branches. -/
inductive Plain (calls : Bool) : C d → Prop where
  | done : Plain calls .done
  | send {i k} : Plain calls k → Plain calls (.send i k)
  | recv {i n k} : Plain calls k → Plain calls (.recv i n k)
  | wait {n ps k} : (∀ i, Plain calls (k i)) → Plain calls (.waitAt n ps k)
  | take {ps k} : (∀ i, Plain calls (k i)) → Plain calls (.consumeAt ps k)
  | get {k} : (∀ c, Plain calls (k c)) → Plain calls (.get k)
  | set {f k} : Keeps f → Plain calls k → Plain calls (.set f k)
  | call {role i j k} : calls = true → (∀ o, Plain calls (k o)) → Plain calls (.orCall role i j k)

abbrev Clean (a : C d) := Plain true a
abbrev Body (a : C d) := Plain false a

theorem Plain.takes {b : Bool} {k : C d} (h : Plain b k) (i : Fin d) (n : ℕ) : Plain b (takeN i n k) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .take (fun _ => ih)

private theorem probe : Body (probeIter (deg := d)) := by
  unfold probeIter; apply Plain.get; intro c
  split
  · exact .done
  · refine Plain.set (fun _ => rfl) ?_; apply Plain.send; apply Plain.send; apply Plain.wait; intro j
    apply Plain.recv; split <;> exact .set (fun _ => rfl) .done

private theorem relay (a : Fin d × Fin d) : Clean (relayBranch a) := by
  unfold relayBranch; dsimp only
  apply Plain.take; intro i; apply Plain.send; apply Plain.take; intro j; apply Plain.send; apply Plain.get; intro c
  split
  · exact .set (fun _ => rfl) (.call rfl (fun _ => .set (fun _ => rfl) .done))
  · exact .set (fun _ => rfl) (.wait (fun _ => .get (fun _ => .call rfl (fun _ => .set (fun _ => rfl) .done))))

/-- The last command may be plugged directly into the next block. The only
other exit writes a nonempty result and halts both interpreters. -/
inductive Plug (k : C d) : C d → C d → Prop where
  | exit : Plug k .done k
  | elect {f : Store d → Store d} : (∀ s, (f s).result ≠ .none) → Plug k (.set f .halt) (.set f .halt)
  | set {f a b} : Keeps f → Plug k a b → Plug k (.set f a) (.set f b)
  | get {f g} : (∀ c, Plug k (f c) (g c)) → Plug k (.get f) (.get g)
  | reset {a b} : Plug k a b → Plug k (.resetCounters a) (.resetCounters b)
  | loop {t body a b} : Body body → Plug k a b → Plug k (.loop t body a) (.loop t body b)
  | par {bs a b} : (∀ c ∈ bs, Clean c) → Plug k a b → Plug k (.par bs a) (.par bs b)
  | send {i a b} : Plug k a b → Plug k (.send i a) (.send i b)
  | recv {i n a b} : Plug k a b → Plug k (.recv i n a) (.recv i n b)
  | take {ps a b} : (∀ p, Plug k (a p) (b p)) → Plug k (.consumeAt ps a) (.consumeAt ps b)

variable {k a b : C d}

theorem Plug.takes (h : Plug k a b) (i : Fin d) (n : ℕ) : Plug k (takeN i n a) (takeN i n b) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .take (fun _ => ih)

private theorem sends (h : Plug k a b) (i : Fin d) (n : ℕ) : Plug k (sendN i n a) (sendN i n b) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .send ih

private theorem ports (op : Fin d → Blk d) (step : ∀ i x y, Plug k x y → Plug k (op i x) (op i y))
    (h : Plug k a b) : Plug k (forPorts op a) (forPorts op b) := by
  unfold forPorts; induction List.finRange d with
  | nil => exact h
  | cons i _ ih => exact step i _ _ ih

private theorem balance (h : Plug k a b) : Plug k (rebalanceB a) (rebalanceB b) := by
  unfold rebalanceB
  apply ports _ (fun i _ _ hp => .get (fun c => sends hp i (2-c.sig i)))
  exact ports _ (fun _ _ _ hp => .get (fun _ => .recv hp)) h

private theorem localCheck (h : Plug k a b) : Plug k (cllB a) (cllB b) := by
  have merge : Keeps (mergeStep (deg := d)) := by intro s; unfold mergeStep; split <;> first | rfl | (split <;> rfl)
  have final : Keeps (finalSplice (deg := d)) := by intro s; unfold finalSplice; split <;> first | rfl | (split <;> rfl)
  unfold cllB; dsimp only
  refine Plug.set (fun _ => rfl) ?_; apply Plug.reset; apply Plug.loop probe; refine Plug.set (fun _ => rfl) ?_
  refine Plug.set (fun _ => rfl) ?_; apply Plug.loop (.set merge .done); apply Plug.get; intro c
  split
  · exact balance (.set final (.set (fun _ => rfl) h))
  · exact .set (fun _ => rfl) h

private theorem globalCheck (h : Plug k a b) : Plug k (cglB a) (cglB b) := by
  unfold cglB; apply Plug.get; intro c; refine Plug.par ?_ (.set (fun _ => rfl) h)
  intro cmd mem; obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; exact .call rfl (fun _ => .set (fun _ => rfl) .done)

theorem checkBody (k : C d) : Plug k (cllB (.get fun c => if c.store.cll then
    cglB (.get fun s => if s.store.cgl then .set (fun v => {v with result := .leader}) .halt else .done) else .done))
    (cllB (.get fun c => if c.store.cll then
    cglB (.get fun s => if s.store.cgl then .set (fun v => {v with result := .leader}) .halt else k) else k)) := by
  apply localCheck; apply Plug.get; intro c; split
  · apply globalCheck; apply Plug.get; intro z; split
    · exact .elect (fun _ => by intro h; cases h)
    · exact .exit
  · exact .exit

theorem relayBody (k : C d) : Plug k (relayB (.get fun c => if c.store.term then
    .set (fun v => {v with result := .nonLeader}) .halt else .done)) (relayB (.get fun c => if c.store.term then
    .set (fun v => {v with result := .nonLeader}) .halt else k)) := by
  have keep : Keeps (afterRelay (deg := d)) := by intro s; unfold afterRelay; dsimp only; split <;> rfl
  apply Plug.reset; apply Plug.get; intro c; apply Plug.par
  · intro cmd mem; obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem; exact relay a
  · apply Plug.set keep; apply Plug.get; intro z; split
    · exact .elect (fun _ => by intro h; cases h)
    · exact .exit

theorem countingBody (k : C d) : Plug k (countB .done) (countB k) := by
  apply Plug.reset; apply Plug.par _ .exit
  intro cmd mem; obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem; exact .send (.recv (.send (.recv .done)))

end EulerianLE.Inline

namespace EulerianLE.Inline
variable {d : ℕ}

inductive Safe : Stack d → Prop where
  | empty : Safe []
  | code {a} : Clean a → Safe [.code a]
  | orf {s k} : (∀ o, Clean (k o)) → Safe [.orf s k]

def Good (c : Env d) : BStep d (Store d) → Prop
  | .finished => True
  | .halt => False
  | .send _ z s | .tau z s => z.store.result = c.store.result ∧ Safe s
  | .block _ f => ∀ i, (f i).1.store.result = c.store.result ∧ Safe (f i).2

theorem good (c : Env d) {s : Stack d} (h : Safe s) : Good c (bstep c s) := by
  cases h with
  | empty => trivial
  | @orf st k hk =>
    obtain ⟨i,j,l⟩ := st
    cases l with
    | ret o => exact ⟨rfl,.code (hk o)⟩
    | i3 | i7 | i12 | f1s | f2s | p11s | p12s => exact ⟨rfl,.orf hk⟩
    | _ => exact fun _ => ⟨rfl,.orf hk⟩
  | code h =>
    cases h with
    | done => exact ⟨rfl,.empty⟩
    | send hk => exact ⟨rfl,.code hk⟩
    | recv hk =>
      rw [bstep]; split
      · exact ⟨rfl,.code hk⟩
      · exact fun _ => ⟨rfl,.code (hk.takes _ _)⟩
    | wait hk | take hk => exact fun p => ⟨rfl,.code (hk p)⟩
    | get hk => exact ⟨rfl,.code (hk c)⟩
    | set same hk => exact ⟨same _,.code hk⟩
    | call _ hk => exact ⟨rfl,.orf hk⟩

inductive Sync {S T X Y : Type} (R : S → T → Prop) : Instr d S X → Instr d T Y → Prop where
  | tau {s t} : R s t → Sync R (.tau s) (.tau t)
  | send {i s t} : R s t → Sync R (.send i s) (.send i t)
  | test {gs f g} : (∀ n i, R (f n i) (g n i)) → Sync R (.test gs none f) (.test gs none g)

def chunkOut (c : Env d) : ChunkIO d := (c.store.result,c.store.pi)
def vote (r : Result) : Outcome := if r = .leader then .leader else .nonLeader
def progOut (c : Env d) := vote c.store.result

def Crew (bs : List (Stack d)) := ∀ s ∈ bs, Safe s

private theorem update {bs : List (Stack d)} (h : Crew bs) (j) {s} (hs : Safe s) : Crew (bs.set j s) := by
  intro b hb; obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp hb
  rw [List.getElem?_set] at eq; split at eq
  · split at eq <;> first | contradiction | (cases eq; exact hs)
  · exact h _ (List.mem_of_getElem? eq)

open ChunkParallel in
theorem parallel {R : State d → State d → Prop} {bs : List (Stack d)} {c : Env d} {s t : Stack d}
    (h : Crew bs)
    (stable : ∀ z, z.store.result = c.store.result → ∀ u, Crew u → R ⟨z,s,some u⟩ ⟨z,t,some u⟩)
    (join : R ⟨c,s,none⟩ ⟨c,t,none⟩) :
    Sync R (RunState.step chunkOut ⟨c,s,some bs⟩) (RunState.step progOut ⟨c,t,some bs⟩) := by
  let xs := withIdx (bs.map (bstep c)) 0
  have member {n b} (mem : (n,b) ∈ xs) : Good c b := by
    obtain ⟨st,at',eq⟩ := pickMem c bs mem
    rw [←eq]; exact good c (h _ (List.mem_of_getElem? at'))
  cases ha : firstActive xs with
  | some u =>
    obtain ⟨n,b⟩ := u; obtain ⟨hm,hfin,hblock⟩ := activeMem xs ha
    have ok := member hm
    unfold xs at ha; simp only [RunState.step,ha]
    cases b with
    | halt => exact False.elim ok
    | finished => contradiction
    | block g f => exact (hblock g f rfl).elim
    | tau z st => exact .tau (stable z ok.1 _ (update h n ok.2))
    | send i z st => exact .send (stable z ok.1 _ (update h n ok.2))
  | none =>
    unfold xs at ha; simp only [RunState.step,ha]; split
    · exact .tau join
    · apply Sync.test; intro n i
      cases e : (blockedOf xs)[n]? with
      | none => simp only [xs] at e; simp only [e]; exact stable _ rfl _ h
      | some u =>
        obtain ⟨j,g,f⟩ := u
        have ok : Good c (.block g f) := member (blockedMem xs (List.mem_of_getElem? e))
        simp only [xs] at e; simp only [e]; exact stable _ (ok i).1 _ (update h j (ok i).2)

end EulerianLE.Inline

namespace EulerianLE.Inline
variable {d : ℕ}

/-- Identical contexts where the commands share a visible action. Divergent
continuations occur only at the bottom of the main stack. -/
inductive Pair (k : C d) (tail : Stack d) : State d → State d → Prop where
  | ready {c : Env d} {a b} : c.store.result = .none → Plug k a b →
      Pair k tail ⟨c,[.code a],none⟩ ⟨c,.code b :: tail,none⟩
  | body {c : Env d} {w a b} : c.store.result = .none → Body w → Plug k a b →
      Pair k tail ⟨c,[.code w,.code a],none⟩ ⟨c,.code w :: .code b :: tail,none⟩
  | group {c : Env d} {a b bs} : c.store.result = .none → Plug k a b → Crew bs →
      Pair k tail ⟨c,[.code a],some bs⟩ ⟨c,.code b :: tail,some bs⟩
  | halt {c : Env d} : c.store.result ≠ .none → Pair k tail ⟨c,[.code .halt],none⟩ ⟨c,.code .halt :: tail,none⟩

variable {k : C d} {tail : Stack d} {s t : State d}

theorem Pair.ctx (p : Pair k tail s t) : s.ctx = t.ctx := by cases p <;> rfl

inductive Decision (k : C d) (tail : Stack d) (s t : State d) : Prop where
  | step : Sync (Pair k tail) (RunState.step chunkOut s) (RunState.step progOut t) → Decision k tail s t
  | halt : s.ctx.store.result ≠ .none → RunState.step chunkOut s = .complete (chunkOut s.ctx) →
      RunState.step progOut t = .complete (progOut s.ctx) → Decision k tail s t
  | exit : s.ctx.store.result = .none → s.main = [.code .done] → s.brs = none →
      t = ⟨s.ctx,.code k :: tail,none⟩ → Decision k tail s t

private theorem inner {c : Env d} {w a b} (h : c.store.result = .none) (hw : Body w) (p : Plug k a b) :
    Sync (Pair k tail) (RunState.step chunkOut ⟨c,[.code w,.code a],none⟩)
      (RunState.step progOut ⟨c,.code w :: .code b :: tail,none⟩) := by
  cases hw with
  | done => exact .tau (.ready h p)
  | send u => exact .send (.body h u p)
  | @recv i n q u =>
    by_cases eq : n = 0 <;> simp only [RunState.step,bstep,eq,↓reduceIte]
    · exact .tau (.body h u p)
    · exact .test (fun _ _ => .body h (u.takes _ _) p)
  | wait u | take u => exact .test (fun _ i => .body h (u i) p)
  | get u => exact .tau (.body h (u c) p)
  | set same u => exact .tau (.body ((same _).trans h) u p)
  | call e => contradiction

theorem Pair.decide (p : Pair k tail s t) : Decision k tail s t := by
  cases p with
  | halt h => exact .halt h rfl rfl
  | group h p crew => exact .step (parallel crew (fun _ eq _ all => .group (eq.trans h) p all) (.ready h p))
  | body h hw p => exact .step (inner h hw p)
  | @ready c a b h p =>
    cases p with
    | exit => exact .exit h rfl rfl rfl
    | elect write => exact .step (.tau (.halt (write _)))
    | set same p => exact .step (.tau (.ready ((same _).trans h) p))
    | get next => exact .step (.tau (.ready h (next c)))
    | reset p => exact .step (.tau (.ready h p))
    | @loop cond w a b body p =>
      apply Decision.step; by_cases eq : cond c = true <;> simp only [RunState.step,bstep,eq,↓reduceIte]
      · exact .tau (.body h body (.loop body p))
      · exact .tau (.ready h p)
    | par ok p =>
      apply Decision.step; apply Sync.tau; apply Pair.group h p
      intro st mem; obtain ⟨cmd,hcmd,rfl⟩ := List.mem_map.mp mem
      exact .code (ok _ hcmd)
    | send p => exact .step (.send (.ready h p))
    | @recv i n a b p =>
      apply Decision.step; by_cases eq : n = 0 <;> simp only [RunState.step,bstep,eq,↓reduceIte]
      · exact .tau (.ready h p)
      · exact .test (fun _ _ => .ready h (p.takes _ _))
    | take p => exact .step (.test (fun _ i => .ready h (p i)))

end EulerianLE.Inline

namespace EulerianLE.Inline
open RoundHistory Stretch
variable {G : Network} {ids : G.V → ℕ} {s : ℕ}

abbrev rounds (ids : G.V → ℕ) (s : ℕ) := (roundsAlg G ids s).progs (dummyInput G)

def Seen (ids : G.V → ℕ) (s : ℕ) (v : G.V) (a : (rounds ids s v).State) :=
  ∃ (α : Run (rounds ids s) (stdTag _)) (t : ℕ), IsFair α ∧ (α.cfg t).status v = .running a

variable {v : G.V} {a : (rounds ids s v).State}

theorem Seen.prev (g : G.IsEulerian) (inj : Function.Injective ids) (le : s ≤ IDmax G ids)
    (hit : Seen ids (s+1) v (.inl a)) : Seen ids s v a := by
  obtain ⟨σ,t,fair,hs⟩ := hit
  obtain ⟨α,_,_,af,_,_,fwd,_⟩ := phases (B := roundAlg G ids (s+1)) (prefixes g inj s le).1 (x := dummyInput G) rfl σ fair
  obtain ⟨n,hn⟩ := fwd t; specialize hn v; rw [hs] at hn
  exact ⟨α,n,af,hn⟩

theorem Seen.output (hit : Seen ids s v a) {o} (e : (rounds ids s v).step a = .complete o) :
    ∃ α : Run (rounds ids s) (stdTag _), IsFair α ∧ α.CompletesWith v o := by
  obtain ⟨α,t,fair,h⟩ := hit
  have act := SchedulerGate.nextOp α t v (by simp [Config.enabled,h,e])
  have leg := α.next t; rw [act] at leg
  simp only [Config.step,h,e,Option.some.injEq] at leg
  exact ⟨α,fair,t+1,by rw [←leg]; simp⟩

theorem Seen.early (g : G.IsEulerian) (inj : Function.Injective ids) (le : s ≤ IDmax G ids)
    (hit : Seen ids s v a) {o} (e : (rounds ids s v).step a = .complete o) : o.1 = .none := by
  obtain ⟨α,af,out⟩ := hit.output e
  have prev := prefixes g inj s le
  choose y done using prev.1.1 (dummyInput G) rfl α af
  rw [unique out (done v)]; exact (prev.2 α af y done).2.2 v

theorem Seen.final (g : G.IsEulerian) (inj : Function.Injective ids)
    {a : (rounds ids (IDmax G ids+1) v).State} (hit : Seen ids (IDmax G ids+1) v a) {o}
    (e : (rounds ids (IDmax G ids+1) v).step a = .complete o) : o.1 ≠ .none := by
  obtain ⟨α,af,out⟩ := hit.output e
  obtain ⟨y,ℓ,done,_,win,_⟩ := election g inj α af
  rw [unique out (done v)]
  by_cases eq : v = ℓ
  · subst v; rw [win.1]; decide
  · rw [win.2 v eq]; decide

end EulerianLE.Inline

namespace EulerianLE.Inline
variable {d : ℕ}

def forever (d : ℕ) : C d := .loop (fun _ => true) (relayChunkB .done) .done

def next (id r : ℕ) : C d := if r ≤ id then repB (id-r) countingChunkB (checkChunkB (forever d)) else forever d

def endCode (id r : ℕ) : C d := if id+1 < r then .done else next id r

def tail (id r : ℕ) : Stack d := if id+1 < r then [.code (forever d)] else []

def Before (id r : ℕ) (o : ChunkIO d) (t : State d) :=
  o.1 = .none ∧ ∃ c : Env d, o = chunkOut c ∧ t = ⟨c,[.code (next id r)],none⟩

/-- Before the counters are reset, even the contexts can differ. Only pair
silent operations there. -/
inductive Lane (id r : ℕ) : State d → State d → Prop where
  | setup {s t a b} : RunState.step chunkOut s = .tau a → RunState.step progOut t = .tau b →
      Lane id r a b → Lane id r s t
  | main {s t} : Pair (endCode id r) (tail id r) s t → Lane id r s t
  | switch {c : Env d} {t} : Before id r (chunkOut c) t → Lane id r ⟨c,[],none⟩ t

private theorem reset {k : C d} {a b} (p : Plug k (.resetCounters a) (.resetCounters b)) : Plug k a b := by
  cases p; assumption

private theorem cleared {k : C d} {a b} {f : Store d → Store d}
    (p : Plug k (.set f (.resetCounters a)) (.set f (.resetCounters b))) : Plug k a b := by
  cases p with | set _ p => exact reset p

theorem beginLane (id : ℕ) : Lane id 0 (chunkProg d (chunkKind 0 id) (.none,[])).init (program1 id d).init := by
  rw [show chunkKind 0 id = .init by simp [chunkKind]]
  have p : endCode id 0 = (repB id countingChunkB (checkChunkB (forever d)) : C d) := by simp [endCode,next]
  have t : tail id 0 = ([] : Stack d) := by simp [tail]
  apply Lane.setup rfl rfl; apply Lane.main; rw [p,t]; exact .ready rfl .exit

theorem openLane (id r : ℕ) (pos : r ≠ 0) (x : ChunkIO d) (c : Env d) (eq : x = chunkOut c) (empty : x.1 = .none) :
    Lane id r (chunkProg d (chunkKind r id) x).init
      ⟨c,.code (chunkB (chunkKind r id) (endCode id r)) :: tail id r,none⟩ := by
  subst x
  cases e : chunkKind r id with
  | init => unfold chunkKind at e; split at e <;> first | contradiction | (split at e <;> first | contradiction | (split at e <;> contradiction))
  | counting =>
    apply Lane.setup rfl rfl; apply Lane.setup rfl rfl; apply Lane.main
    exact .ready empty (reset (countingBody _))
  | check =>
    apply Lane.setup rfl rfl; apply Lane.setup rfl rfl; apply Lane.setup rfl rfl; apply Lane.main
    exact .ready empty (cleared (checkBody _))
  | relay =>
    apply Lane.setup rfl rfl; apply Lane.setup rfl rfl; apply Lane.main
    exact .ready empty (reset (relayBody _))

/-- At a handoff, either Program 1 is already at freshB, or it has one
loop-unrolling operation to match the composition's silent switch. -/
theorem advance {id r : ℕ} {x : ChunkIO d} {t : State d} (h : Before id r x t) :
    let s := (chunkProg d (chunkKind (r+1) id) x).init
    (Lane id (r+1) s t ∧ ∃ z, RunState.step progOut t = .tau z) ∨
      ∃ z, RunState.step progOut t = .tau z ∧ Lane id (r+1) s z := by
  obtain ⟨empty,c,eq,rfl⟩ := h
  dsimp only
  have p := openLane id (r+1) (by omega) x c eq empty
  by_cases lt : r < id
  · left
    have old : next id r = (countingChunkB (next id (r+1)) : C d) := by
      simp only [next,if_pos lt.le,if_pos (show r+1 ≤ id from lt)]; rw [show id-r = (id-(r+1))+1 by omega,repB]
    have k : chunkKind (r+1) id = .counting := by simp [chunkKind,show r+1 ≤ id from lt]
    rw [old,k]; rw [k] at p; simp only [endCode,tail,if_neg (show ¬id+1 < r+1 by omega)] at p
    exact ⟨p,_,rfl⟩
  · rcases eq_or_lt_of_le (le_of_not_gt lt) with rfl|more
    · left; simp [next,chunkKind,endCode,tail,repB] at p ⊢; exact ⟨p,_,rfl⟩
    · right
      have k : chunkKind (r+1) id = .relay := by simp [chunkKind,show ¬ r+1 ≤ id by omega,show r ≠ id by omega]
      rw [k] at p; simp only [endCode,tail,if_pos (show id+1 < r+1 by omega)] at p
      rw [k,next,if_neg (by omega)]; exact ⟨_,rfl,p⟩

end EulerianLE.Inline

namespace EulerianLE.Inline
variable {d id r : ℕ} {A : Type}

inductive Choice (id r : ℕ) (R : A → State d → Prop) (w : Store d) (t : State d) : Instr d A (ChunkIO d) → Prop where
  | together {a b} : RunState.step progOut t = .tau b → R a b → Choice id r R w t (.tau a)
  | skip {a b} : RunState.step progOut t = .tau b → R a t → Choice id r R w t (.tau a)
  | send {i a b} : w = t.ctx.store → RunState.step progOut t = .send i b → R a b → Choice id r R w t (.send i a)
  | test {gs f g} : w = t.ctx.store → RunState.step progOut t = .test gs none g →
      (∀ n i, R (f n i) (g n i)) → Choice id r R w t (.test gs none f)
  | pass {o} : Before id r o t → Choice id r R w t (.complete o)
  | halt {o} : o.1 ≠ Result.none → w = t.ctx.store → RunState.step progOut t = .complete (vote o.1) →
      Choice id r R w t (.complete o)

private theorem active (id r : ℕ) (c : Env d) : ∃ u, RunState.step progOut ⟨c,[.code (next id r)],none⟩ = .tau u := by
  unfold next; split
  · cases id-r <;> exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem Lane.choice {s t : State d} (rel : Lane id r s t) :
    Choice id r (Lane id r) s.ctx.store t (RunState.step chunkOut s) := by
  cases rel with
  | setup ha hb h => rw [ha]; exact .together hb h
  | switch h => exact .pass h
  | main p =>
    have same := congrArg Ctx.store p.ctx
    cases p.decide with
    | halt ne a b => rw [a]; exact .halt ne same b
    | step h =>
      generalize ea : RunState.step chunkOut s = a at h ⊢
      generalize eb : RunState.step progOut t = b at h
      cases h with
      | tau p => exact .together eb (.main p)
      | send p => exact .send same eb (.main p)
      | test ps => exact .test same eb (fun n i => .main (ps n i))
    | exit empty main brs eq =>
      subst t; obtain ⟨c,m,b⟩ := s; change m = _ at main; change b = _ at brs; subst m b
      change c.store.result = .none at empty
      have sw : Lane id r ⟨c,[],none⟩ ⟨c,[.code (next id r)],none⟩ := .switch ⟨empty,c,rfl,rfl⟩
      by_cases more : id+1 < r
      · have loop : next id r = forever d := by rw [next,if_neg (by omega)]
        rw [loop] at sw; simp only [endCode,tail,if_pos more]; exact .together rfl sw
      · obtain ⟨z,go⟩ := active id r c
        simp only [endCode,tail,if_neg more]; exact .skip go sw

end EulerianLE.Inline

namespace EulerianLE.Inline
variable {d : ℕ}

abbrev Form (id d r : ℕ) := roundsProg id d r (.none,[])

def Related (id d : ℕ) : (r : ℕ) → (Form id d r).State → State d → Prop
  | 0, s, t => Lane id 0 s t
  | r+1, .inl s, t => Related id d r s t
  | r+1, .inr ⟨_,s⟩, t => Lane id (r+1) s t

theorem initial (id : ℕ) (r : ℕ) : Related id d r (Form id d r).init (program1 id d).init := by
  induction r with
  | zero => exact beginLane id
  | succ r ih => exact ih

variable {G : Network} {ids : G.V → ℕ} {v : G.V}

abbrev Bind (ids : G.V → ℕ) (r : ℕ) (v : G.V) := Related (ids v) (G.deg v) r
abbrev look (ids : G.V → ℕ) (r : ℕ) (v : G.V) := roundsStore (ids v) (G.deg v) r (dummyInput G v)

theorem choose (g : G.IsEulerian) (inj : Function.Injective ids) (r : ℕ) (le : r ≤ IDmax G ids+1)
    {s : (rounds ids r v).State} {t : State (G.deg v)} (seen : Seen ids r v s) (rel : Bind ids r v s t) :
    Choice (ids v) r (Bind ids r v) (look ids r v s) t ((rounds ids r v).step s) := by
  induction r with
  | zero => exact Lane.choice rel
  | succ r ih =>
    change (Form (ids v) (G.deg v) r).State ⊕ Σ o : CIO G v, (chunkProg _ (chunkKind (r+1) (ids v)) o).State at s
    cases s with
    | inl a =>
      have h := ih (by omega) (Seen.prev g inj (by omega) seen) rel
      let F := Form (ids v) (G.deg v) r
      let K := fun o => chunkProg (G.deg v) (chunkKind (r+1) (ids v)) o
      change Choice _ _ _ (look ids r v a) _ ((F.comp K).step (.inl a))
      change Choice _ _ _ _ _ (F.step a) at h
      simp only [NodeProg.comp]; generalize e : F.step a = op at h ⊢
      cases h with
      | together eq h => exact .together eq h
      | skip eq h => exact .skip eq h
      | send same eq h => exact .send same eq h
      | test same eq h => exact .test same eq h
      | pass hb =>
        rcases advance hb with ⟨h,b,eq⟩|⟨b,eq,h⟩
        · exact .skip eq h
        · exact .together eq h
      | halt ne _ _ => exact (ne (Seen.early g inj (by omega) (Seen.prev g inj (by omega) seen) e)).elim
    | inr b =>
      obtain ⟨o,a⟩ := b
      have h := Lane.choice (id := ids v) (r := r+1) (s := a) (t := t) rel
      change Choice (ids v) (r+1) (Bind ids (r+1) v) a.ctx.store t ((RunState.step chunkOut a).map (fun s => .inr ⟨o,s⟩))
      generalize RunState.step chunkOut a = op at h ⊢
      cases h with
      | together eq h => exact .together eq h
      | skip eq h => exact .skip eq h
      | send same eq h => exact .send same eq h
      | test same eq h => exact .test same eq h
      | pass hb => exact .pass hb
      | halt ne same eq => exact .halt ne same eq

end EulerianLE.Inline

namespace EulerianLE.Lockstep

/-- A skip is always a local reference operation at a point where the
shortened program is itself ready to do a local operation. -/
inductive Fits {d : ℕ} {S T X Y : Type} (R : S → T → Prop) (out : X → Y) (showing front : Prop) (t : T) :
    Instr d S X → Instr d T Y → Prop where
  | tau {a b} : R a b → Fits R out showing front t (.tau a) (.tau b)
  | skip {a b} : front → R a t → Fits R out showing front t (.tau a) (.tau b)
  | send {i a b} : showing → R a b → Fits R out showing front t (.send i a) (.send i b)
  | test {gs f g p q} : showing → Option.Rel R p q → (∀ n i, R (f n i) (g n i)) →
      Fits R out showing front t (.test gs p f) (.test gs q g)
  | done {x} : showing → Fits R out showing front t (.complete x) (.complete (out x))

inductive Both {S T X Y : Type} (R : S → T → Prop) (out : X → Y) : Status S X → Status T Y → Prop where
  | asleep : Both R out .asleep .asleep
  | running {s t} : R s t → Both R out (.running s) (.running t)
  | done {x} : Both R out (.completed x) (.completed (out x))

variable {G : Network} {X Y : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (X v)} {Q : ∀ v, NodeProg (G.deg v) (Y v)}
    {p : Tag P} {q : Tag Q}

structure Bridge {P : ∀ v, NodeProg (G.deg v) (X v)} {Q : ∀ v, NodeProg (G.deg v) (Y v)} (p : Tag P) (q : Tag Q) where
  rel : ∀ v, (P v).State → (Q v).State → Prop
  out : ∀ v, X v → Y v
  front : ∀ v, (P v).State → Prop
  left : ∀ v, (P v).State → Store (G.deg v)
  right : ∀ v, (Q v).State → Store (G.deg v)
  start : ∀ v, rel v (P v).init (Q v).init
  rule : ∀ σ : Run P p, ∀ n v s t, (σ.cfg n).status v = .running s → rel v s t →
    Fits (rel v) (out v) (p v s = q v t ∧ left v s = right v t) (front v s) t ((P v).step s) ((Q v).step t)
  finite : ∀ σ : Run P p, ∃ n, ∀ u, n ≤ u → ∀ v s, (σ.cfg u).status v = .running s → front v s → σ.ev u ≠ some (.op v)

variable (b : Bridge p q)
structure Align (a : Config G P) (c : Config G Q) : Prop where
  status : ∀ v, Both (b.rel v) (b.out v) (a.status v) (c.status v)
  sent : a.sent = c.sent
  consumed : a.consumed = c.consumed
  queue : a.queue = c.queue
  transit : a.transit = c.transit

variable {b} {a : Config G P} {c : Config G Q}

theorem Align.update (h : Align b a c) (v) {s t} (st : Both (b.rel v) (b.out v) s t) (w) :
    Both (b.rel w) (b.out w) (Function.update a.status v s w) (Function.update c.status v t w) := by
  by_cases eq : w = v
  · subst w; simpa using st
  · simpa [eq] using h.status w

theorem Align.lens (h : Align b a c) (v) : a.lens v = c.lens v := by unfold Config.lens; rw [h.queue]

theorem Align.enabled (σ : Run P p) (n) (h : Align b (σ.cfg n) c) (v) : (σ.cfg n).enabled v = c.enabled v := by
  have st := h.status v
  unfold Config.enabled
  generalize hs : (σ.cfg n).status v = s at st ⊢
  generalize c.status v = t at st ⊢
  cases st with
  | asleep | done => rfl
  | running r =>
    have fit := b.rule σ n v _ _ hs r
    rename_i x y
    dsimp only
    generalize (P v).step x = i at fit ⊢
    generalize (Q v).step y = j at fit ⊢
    cases fit with
    | test _ fb _ => cases fb <;> simp [h.lens]
    | _ => rfl

theorem Align.quiet (σ : Run P p) (n) (h : Align b (σ.cfg n) c) : (σ.cfg n).Quiet ↔ c.Quiet := by
  simp only [Config.Quiet,h.enabled σ n]

end EulerianLE.Lockstep

namespace EulerianLE.Lockstep
variable {G : Network} {X Y : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (X v)} {Q : ∀ v, NodeProg (G.deg v) (Y v)}
    {p : Tag P} {q : Tag Q} {b : Bridge p q} {a z : Config G P} {c w : Config G Q}

def Skip (b : Bridge p q) (a : Config G P) (e : Option (Event G)) :=
  ∃ v s, e = some (.op v) ∧ a.status v = .running s ∧ b.front v s ∧ ∃ u, (P v).step s = .tau u

private theorem op {v} {s t} (ha : a.status v = .running s) (hc : c.status v = .running t)
    (h : Align b a c)
    (fit : Fits (b.rel v) (b.out v) (p v s = q v t ∧ b.left v s = b.right v t) (b.front v s) t ((P v).step s) ((Q v).step t))
    (step : a.step p (.op v) = some z) (go : c.step q (.op v) = some w) :
    Align b z w ∨ (Align b z c ∧ Skip b a (some (.op v))) := by
  simp only [Config.step,ha,hc,h.lens v] at step go
  generalize hi : (P v).step s = i at fit step
  generalize (Q v).step t = j at fit go
  cases fit with
  | skip front r =>
    cases Option.some.inj step
    right; refine ⟨⟨?_,h.sent,h.consumed,h.queue,h.transit⟩,v,s,rfl,ha,front,_,hi⟩
    intro u; by_cases e : u = v
    · subst u; simp only [Function.update_self,hc]; exact .running r
    · simpa [e] using h.status u
  | tau r =>
    cases Option.some.inj step; cases Option.some.inj go
    exact .inl ⟨h.update v (.running r),h.sent,h.consumed,h.queue,h.transit⟩
  | done _ =>
    cases Option.some.inj step; cases Option.some.inj go
    exact .inl ⟨h.update v .done,h.sent,h.consumed,h.queue,h.transit⟩
  | send showEq r =>
    cases Option.some.inj step; cases Option.some.inj go
    exact .inl ⟨h.update v (.running r),by simp [h.sent],h.consumed,h.queue,by simp [h.transit,showEq.1]⟩
  | @test gs f g x y _ fb ok =>
    left; cases e : fireFrom (c.lens v) gs 0 with
    | none =>
      cases fb with
      | none => simp [e] at go
      | some r =>
        simp only [e,Option.some.injEq] at step go; subst z w
        exact ⟨h.update v (.running r),h.sent,h.consumed,h.queue,h.transit⟩
    | some u =>
      obtain ⟨n,guard,i⟩ := u
      cases take : guard.take <;> simp only [e,take,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at step go <;> subst z w
      all_goals exact ⟨h.update v (.running (ok n i)),h.sent,by simp [h.consumed],by simp [h.queue],h.transit⟩

theorem Align.legal (σ : Run P p) (n) (h : Align b (σ.cfg n) c) (e : Event G) :
    ((σ.cfg n).step p e).isSome = (c.step q e).isSome := by
  cases e with
  | op v => rw [SchedulerGate.opPossible,SchedulerGate.opPossible,h.enabled σ n]
  | wake v =>
    have st := h.status v
    simp only [Config.step,h.quiet σ n]
    generalize (σ.cfg n).status v = a at st ⊢; generalize c.status v = z at st ⊢
    cases st <;> by_cases quiet : c.Quiet <;> simp [quiet]
  | deliver i => simp only [Config.step,h.transit,h.quiet σ n]; split <;> first | rfl | (split <;> rfl)

theorem Align.advance (σ : Run P p) (n) (h : Align b (σ.cfg n) c) (e : Event G)
    (step : (σ.cfg n).step p e = some z) (go : c.step q e = some w) :
    Align b z w ∨ (Align b z c ∧ Skip b (σ.cfg n) (some e)) := by
  cases e with
  | deliver i =>
    left; cases ht : c.transit i <;> by_cases quiet : c.Quiet <;>
      simp [Config.step,h.transit,h.quiet σ n,ht,quiet] at step go
    subst z w; exact ⟨h.status,h.sent,h.consumed,by simp [h.queue],by simp [h.transit]⟩
  | wake v =>
    left; have st := h.status v
    cases ha : (σ.cfg n).status v <;> cases hc : c.status v <;> by_cases quiet : c.Quiet <;>
      simp [Config.step,h.quiet σ n,ha,hc,quiet] at step go
    subst z w; exact ⟨h.update v (.running (b.start v)),h.sent,h.consumed,h.queue,h.transit⟩
  | op v =>
    have st := h.status v
    cases ha : (σ.cfg n).status v with
    | asleep | completed => simp [Config.step,ha] at step
    | running s =>
      cases hc : c.status v with
      | asleep | completed => simp [Config.step,hc] at go
      | running t =>
        rw [ha,hc] at st; cases st with
        | running r => exact op ha hc h (b.rule σ n v s t ha r) step go

end EulerianLE.Lockstep

namespace EulerianLE.Lockstep
open Stretch
variable {G : Network} {X Y : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (X v)} {Q : ∀ v, NodeProg (G.deg v) (Y v)}
    {p : Tag P} {q : Tag Q}

structure Track (b : Bridge p q) (σ : Run P p) (ρ : Run Q q) (m : ℕ → ℕ) : Prop where
  start : m 0 = 0
  state : ∀ n, Align b (σ.cfg n) (ρ.cfg (m n))
  event : ∀ n, σ.ev n = ρ.ev (m n)
  tick : ∀ n, m (n+1) = m n + 1 ∨ m (n+1) = m n ∧ Skip b (σ.cfg n) (σ.ev n)

variable {b : Bridge p q} {σ : Run P p} {ρ : Run Q q} {m : ℕ → ℕ}

private theorem progress (b : Bridge p q) (ρ : Run Q q) : ∃ (σ : Run P p) (m : ℕ → ℕ),
    m 0 = 0 ∧ (∀ n e z, ρ.ev (m n) = some e → (σ.cfg n).step p e = some z → σ.ev n = some e) ∧
    ∀ n, (Align b (σ.cfg (n+1)) (ρ.cfg (m n+1)) ∧ m (n+1) = m n+1) ∨
      (¬Align b (σ.cfg (n+1)) (ρ.cfg (m n+1)) ∧ m (n+1) = m n) := by
  classical
  choose f hf using pick p
  let states : ℕ → Config G P × ℕ := Nat.rec (Config.init _,0) fun _ a =>
    let z := (f a.1 (ρ.ev a.2)).2
    (z,if Align b z (ρ.cfg (a.2+1)) then a.2+1 else a.2)
  let c n := (states n).1
  let m n := (states n).2
  let ev (n) := (f (c n) (ρ.ev (m n))).1
  have next (n) : Next p (c n) (ev n) (c (n+1)) := (hf _ _).1
  let σ : Run P p := ⟨c,ev,rfl,by intro n; have h := next n; cases e : ev n <;> simpa only [Next,e] using h⟩
  refine ⟨σ,m,rfl,?_,?_⟩
  · intro n e z h k; exact congrArg Prod.fst ((hf (c n) _).2 e z h k)
  · intro n
    have eq : m (n+1) = if Align b (σ.cfg (n+1)) (ρ.cfg (m n+1)) then m n+1 else m n := rfl
    split at eq <;> first | exact Or.inl ⟨by assumption,eq⟩ | exact Or.inr ⟨by assumption,eq⟩

theorem track (b : Bridge p q) (ρ : Run Q q) : ∃ (σ : Run P p) (m : ℕ → ℕ), Track b σ ρ m := by
  obtain ⟨σ,m,start,request,inc⟩ := progress b ρ
  have advance (n) (h : Align b (σ.cfg n) (ρ.cfg (m n))) : σ.ev n = ρ.ev (m n) ∧
      Align b (σ.cfg (n+1)) (ρ.cfg (m (n+1))) ∧
      (m (n+1) = m n+1 ∨ m (n+1) = m n ∧ Skip b (σ.cfg n) (σ.ev n)) := by
    have leg := σ.next n; have go := ρ.next (m n)
    cases e : ρ.ev (m n) with
    | none =>
      rw [e] at go
      have zero : σ.ev n = none := by
        cases ev : σ.ev n with
        | none => rfl
        | some a => rw [ev] at leg; have same := h.legal σ n a; rw [leg,go.2] at same; contradiction
      rw [zero] at leg
      have after : Align b (σ.cfg (n+1)) (ρ.cfg (m n+1)) := by rw [leg.1,go.1]; exact h
      have step := ((inc n).resolve_right (fun f => f.1 after)).2
      exact ⟨zero,by rw [step]; exact after,Or.inl step⟩
    | some a =>
      rw [e] at go
      have same := h.legal σ n a; rw [go] at same
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp same
      have ev := request n a z e hz; rw [ev] at leg
      refine ⟨ev,?_⟩; rcases inc n with ⟨after,step⟩|⟨no,step⟩
      · exact ⟨by rw [step]; exact after,Or.inl step⟩
      · obtain ⟨after,skip⟩ := (h.advance σ n a leg go).resolve_left no
        exact ⟨by rw [step]; exact after,Or.inr ⟨step,by rw [ev]; exact skip⟩⟩
  have inv (n) : Align b (σ.cfg n) (ρ.cfg (m n)) := by
    induction n with
    | zero => rw [start,σ.start,ρ.start]; exact ⟨fun _ => .asleep,rfl,rfl,rfl,rfl⟩
    | succ n ih => exact (advance n ih).2.1
  exact ⟨σ,m,start,inv,fun n => (advance n (inv n)).1,fun n => (advance n (inv n)).2.2⟩

theorem Track.mono (h : Track b σ ρ m) : Monotone m := by
  apply monotone_nat_of_le_succ; intro n; rcases h.tick n with e|⟨e,_⟩ <;> omega

theorem Track.onto (h : Track b σ ρ m) : Function.Surjective m := by
  obtain ⟨N,off⟩ := b.finite σ
  have up (n) (le : N ≤ n) : m (n+1) = m n+1 := by
    rcases h.tick n with e|⟨_,v,s,ev,hs,front,_⟩
    · exact e
    · exact (off n le v s hs front ev).elim
  intro t; induction t with
  | zero => exact ⟨0,h.start⟩
  | succ t ih =>
    obtain ⟨n,e⟩ := ih
    have reach (k) (le : n ≤ k) : ∃ u, m u = t+1 ∨ (k ≤ u ∧ m u = t) := by
      induction k,le using Nat.le_induction with
      | base => exact ⟨n,Or.inr ⟨le_rfl,e⟩⟩
      | succ k le ih =>
        obtain ⟨u,eq|⟨ku,eq⟩⟩ := ih
        · exact ⟨u,Or.inl eq⟩
        · refine ⟨u+1,?_⟩; rcases h.tick u with a|⟨a,_⟩ <;> omega
    obtain ⟨u,eq|⟨le,eq⟩⟩ := reach (max n N) (le_max_left _ _)
    · exact ⟨u,eq⟩
    · exact ⟨u+1,(up u ((le_max_right _ _).trans le)).trans (congrArg Nat.succ eq)⟩

end EulerianLE.Lockstep

namespace EulerianLE.Inline
open Lockstep RoundHistory Stretch
variable {G : Network} {ids : G.V → ℕ}

abbrev finalRef (ids : G.V → ℕ) := rounds ids (IDmax G ids+1)
abbrev actual (ids : G.V → ℕ) := fun v => program1 (ids v) (G.deg v)

def bridge (g : G.IsEulerian) (inj : Function.Injective ids) : Bridge (stdTag (finalRef ids)) (stdTag (actual ids)) where
  rel := Bind ids (IDmax G ids+1)
  out := fun _ o => vote o.1
  front := fun _ _ => True
  left := look ids (IDmax G ids+1)
  right := fun v => program1Store (ids v) (G.deg v)
  start := fun v => initial (ids v) _
  finite := by
    intro σ; obtain ⟨u,h⟩ := (prefixesStop g inj _ le_rfl).halt _ rfl σ
    exact ⟨u,fun t le _ _ _ _ => by rw [h t le]; intro h; cases h⟩
  rule := by
    intro σ n v s t hs r
    have hit : Seen ids (IDmax G ids+1) v s := ⟨σ,n,fairOfEnds ((prefixesStop g inj _ le_rfl).halt _ rfl) σ,hs⟩
    have h := choose g inj _ le_rfl hit r
    change Fits _ _ _ _ _ ((rounds ids (IDmax G ids+1) v).step s) (RunState.step progOut t)
    generalize e : (rounds ids (IDmax G ids+1) v).step s = i at h ⊢
    cases h with
    | together eq h => rw [eq]; exact .tau h
    | skip eq h => rw [eq]; exact .skip trivial h
    | send same eq h => rw [eq]; exact .send ⟨rfl,same⟩ h
    | test same eq h => rw [eq]; exact .test ⟨rfl,same⟩ .none h
    | pass hb => exact (hit.final g inj e hb.1).elim
    | halt _ same eq => rw [eq]; exact .done ⟨rfl,same⟩

theorem completed {g : G.IsEulerian} {inj : Function.Injective ids} {σ : Run (finalRef ids) (stdTag _)}
    {ρ : Run (actual ids) (stdTag _)} {m} (h : Track (bridge g inj) σ ρ m) (n) (v) :
    ((σ.cfg n).status v).isDone = ((ρ.cfg (m n)).status v).isDone := by
  have st := (h.state n).status v
  generalize (σ.cfg n).status v = a at st ⊢; generalize (ρ.cfg (m n)).status v = z at st ⊢
  cases st <;> rfl

theorem elect (g : G.IsEulerian) (inj : Function.Injective ids) (ρ : Run (actual ids) (stdTag _)) :
    ∃ ℓ, ids ℓ = IDmax G ids ∧ (∀ v, ρ.CompletesWith v (if ids v = IDmax G ids then .leader else .nonLeader)) ∧ Last ρ ℓ := by
  obtain ⟨σ,m,h⟩ := track (bridge g inj) ρ
  obtain ⟨y,ℓ,out,top,win,last⟩ := election g inj σ (fairOfEnds ((prefixesStop g inj _ le_rfl).halt _ rfl) σ)
  refine ⟨ℓ,top,?_,?_⟩
  · intro v; obtain ⟨n,hn⟩ := out v
    have st := (h.state n).status v; rw [hn] at st
    have eq : (ρ.cfg (m n)).status v = .completed (vote (y v).1) := by
      generalize (ρ.cfg (m n)).status v = a at st ⊢; cases st; rfl
    refine ⟨m n,?_⟩; rw [eq]; by_cases e : v = ℓ
    · subst v; simp [top,win.1,vote]
    · have low : ids v ≠ IDmax G ids := fun h => e (inj (h.trans top.symm))
      simp [low,win.2 v e,vote]
  · intro t done v; obtain ⟨n,rfl⟩ := h.onto t
    exact (completed h n v).symm.trans (last n ((completed h n ℓ).trans done) v)

theorem strictLast (G : Network) (g : G.IsEulerian) (ids : G.V → ℕ) (inj : Function.Injective ids)
    (ρ : Run (actual ids) (stdTag _)) (ℓ) (lead : ρ.CompletesWith ℓ .leader) (w) (ne : w ≠ ℓ) :
    ∃ tw, ρ.CompletesAt w tw ∧ ∀ tℓ, ρ.CompletesAt ℓ tℓ → tw < tℓ := by
  obtain ⟨u,eq,out,last⟩ := elect g inj ρ
  have yes := unique lead (out ℓ)
  have same : ℓ = u := by split at yes <;> first | contradiction | (apply inj; exact (by assumption : ids ℓ = IDmax G ids).trans eq.symm)
  subst u
  obtain ⟨n,hn⟩ := out w
  obtain ⟨t,_,ht⟩ := prior (ρ := ρ) (v := w) (u := n) (by rw [hn]; rfl)
  exact ⟨t,ht,fun b => strict last w ne t b ht⟩

end EulerianLE.Inline

namespace EulerianLE.ScheduleKey
variable {G : Network} {X : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (X v)} {tag : Tag P}
    {σ ρ : Run P tag}

def external : Option (Event G) → Option (Event G)
  | some (.op _) => none
  | e => e

theorem append (ρ : Run P tag) (t) : ρ.schedTrace (t+1) = ρ.schedTrace t ++ (external (ρ.ev t)).toList := by
  rw [Run.schedTrace,Run.schedTrace,List.range_succ,List.filterMap_append]
  cases h : ρ.ev t with
  | none => simp [h,external]
  | some e => cases e <;> simp [h,external]

private theorem grows (σ : Run P tag) {t u} (le : t ≤ u) : ∃ l, σ.schedTrace u = σ.schedTrace t ++ l := by
  induction u,le using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ u _ ih => obtain ⟨l,h⟩ := ih; rw [append,h,List.append_assoc]; exact ⟨_,rfl⟩

private theorem observed (sched : SameSeq σ.schedTrace ρ.schedTrace) (n) (eq : σ.schedTrace n = ρ.schedTrace n)
    {e f} (a : external (σ.ev n) = some e) (b : external (ρ.ev n) = some f) : e = f := by
  obtain ⟨u,h⟩ := sched.1 (n+1); rw [append,eq,a] at h
  by_cases le : u ≤ n
  · obtain ⟨l,hl⟩ := grows ρ le
    have len := congrArg List.length h; rw [hl] at len; simp at len
  · obtain ⟨l,hl⟩ := grows ρ (show n+1 ≤ u by omega)
    rw [hl,append ρ n,b,List.append_assoc] at h
    have same := List.append_cancel_left h; exact (List.cons.inj same).1

private theorem simultaneous (n) (eq : σ.cfg n = ρ.cfg n) (silent : external (σ.ev n) = none) : σ.ev n = ρ.ev n := by
  have h := σ.next n
  cases e : σ.ev n with
  | none =>
    rw [e] at h; have k := ρ.next n; cases f : ρ.ev n with
    | none => rfl
    | some b => rw [f,←eq] at k; change (σ.cfg n).step tag b = some _ at k; rw [h.2] at k; contradiction
  | some a => cases a with
    | wake | deliver => simp [external,e] at silent
    | op v =>
      rw [e] at h; symm; apply SchedulerGate.nextOp
      rw [←eq,←SchedulerGate.opPossible (tag := tag),h]; rfl

theorem determine (sched : SameSeq σ.schedTrace ρ.schedTrace) : σ = ρ := by
  have event (n) (s : σ.cfg n = ρ.cfg n) (h : σ.schedTrace n = ρ.schedTrace n) : σ.ev n = ρ.ev n := by
    cases a : external (σ.ev n) with
    | none => exact simultaneous n s a
    | some e =>
      cases b : external (ρ.ev n) with
      | none => exact (simultaneous n s.symm b).symm
      | some f =>
        have k := observed sched n h a b; subst f
        have expand {x : Option (Event G)} (h : external x = some e) : x = some e := by
          cases x with
          | none => contradiction
          | some x => cases x <;> first | exact h | contradiction
        exact (expand a).trans (expand b).symm
  have joint (n) : σ.cfg n = ρ.cfg n ∧ σ.schedTrace n = ρ.schedTrace n := by
    induction n with
    | zero => exact ⟨σ.start.trans ρ.start.symm,rfl⟩
    | succ n ih =>
      obtain ⟨s,h⟩ := ih
      have ev := event n s h
      refine ⟨?_,by rw [append,append,ev,h]⟩
      have u := σ.next n; have v := ρ.next n; rw [ev,s] at u
      cases e : ρ.ev n with
      | none => rw [e] at u v; exact u.1.trans v.1.symm
      | some a => rw [e] at u v; exact Option.some.inj (u.symm.trans v)
  have st : σ.cfg = ρ.cfg := funext fun n => (joint n).1
  have ev : σ.ev = ρ.ev := funext fun n => event n (joint n).1 (joint n).2
  cases σ; cases ρ; simp only at st ev; cases st; cases ev; rfl

end EulerianLE.ScheduleKey

namespace EulerianLE.Lockstep
open ScheduleKey
variable {G : Network} {X Y : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (X v)} {Q : ∀ v, NodeProg (G.deg v) (Y v)}
    {p : Tag P} {q : Tag Q} {b : Bridge p q} {σ : Run P p} {ρ : Run Q q} {m : ℕ → ℕ}

abbrev Vars (G : Network) (v : G.V) := Store (G.deg v)

def seen (σ : Run P p) (look : ∀ v, (P v).State → Store (G.deg v)) (n : ℕ) : Option (ExtEv G (Vars G)) :=
  match σ.ev n with
  | some (.wake v) => some (.wake v)
  | some (.deliver i) => some (.deliver i)
  | some (.op v) =>
    match (σ.cfg n).status v, (σ.cfg n).act v with
    | .running s, some a => some (.act v a (look v s))
    | _,_ => none
  | none => none

theorem Align.observed {c : Config G Q} (σ : Run P p) (n) (h : Align b (σ.cfg n) c) (v) :
    (σ.cfg n).observed v = c.observed v := by
  have st := h.status v
  unfold Config.observed
  generalize hs : (σ.cfg n).status v = s at st ⊢; generalize c.status v = t at st ⊢
  cases st with
  | asleep | done => rfl
  | @running x y r =>
    have fit := b.rule σ n v _ _ hs r
    dsimp only; generalize (P v).step x = i at fit ⊢; generalize (Q v).step y = j at fit ⊢
    cases fit <;> simp [h.lens,h.queue]

private theorem visible (h : Track b σ ρ m) (n) : seen σ b.left n = seen ρ b.right (m n) := by
  unfold seen; rw [h.event n]
  cases hevent : ρ.ev (m n) with
  | none => rfl
  | some e => cases e with
    | wake | deliver => rfl
    | op v =>
      have z := h.state n; have st := z.status v
      dsimp only
      unfold Config.act
      generalize hs : (σ.cfg n).status v = s at st ⊢; generalize (ρ.cfg (m n)).status v = t at st ⊢
      cases st with
      | asleep | done => rfl
      | @running x y r =>
        have fit := b.rule σ n v _ _ hs r
        dsimp only; generalize (P v).step x = i at fit ⊢; generalize (Q v).step y = j at fit ⊢
        cases fit with
        | skip | tau => rfl
        | @test gs _ _ _ _ same _ _ =>
          dsimp only
          rw [z.lens v]
          cases fireFrom ((ρ.cfg (m n)).lens v) gs 0 with
          | none => rfl
          | some a => obtain ⟨k,g,i⟩ := a; cases ht : g.take <;> simp [ht,same.2]
        | send same _ | done same => simp [same.2]

private theorem extSucc (σ : Run P p) (look : ∀ v, (P v).State → Store (G.deg v)) (t) :
    σ.extTrace (α := Vars G) look (t+1) = σ.extTrace (α := Vars G) look t ++ (seen σ look t).toList := by
  change (List.range (t+1)).filterMap (seen σ look) = (List.range t).filterMap (seen σ look) ++ _
  rw [List.range_succ,List.filterMap_append]; cases e : seen σ look t <;> simp [e]

theorem Track.traces (h : Track b σ ρ m) (n) : σ.schedTrace n = ρ.schedTrace (m n) ∧
    σ.extTrace (α := Vars G) b.left n = ρ.extTrace (α := Vars G) b.right (m n) := by
  induction n with
  | zero => rw [h.start]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [append,extSucc,ih.1,ih.2]
    rcases h.tick n with e|⟨e,v,s,ev,hs,_,u,op⟩
    · rw [e,append,extSucc,h.event,visible h]; exact ⟨rfl,rfl⟩
    · simp [e,seen,external,ev,hs,Config.act,op]

theorem equivalence (b : Bridge p q) (ρ : Run Q q) (σ : Run P p) (sched : SameSeq ρ.schedTrace σ.schedTrace) :
    SameSeq (ρ.extTrace (α := Vars G) b.right) (σ.extTrace (α := Vars G) b.left) := by
  obtain ⟨τ,m,h⟩ := track b ρ
  have eq : τ = σ := by
    apply determine; constructor
    · intro n; obtain ⟨u,e⟩ := sched.1 (m n); exact ⟨u,(h.traces n).1.trans e⟩
    · intro n; obtain ⟨u,e⟩ := sched.2 n; obtain ⟨k,rfl⟩ := h.onto u; exact ⟨k,(h.traces k).1.trans e⟩
  subst τ; constructor
  · intro n; obtain ⟨k,rfl⟩ := h.onto n; exact ⟨k,(h.traces k).2.symm⟩
  · exact fun n => ⟨_,(h.traces n).2.symm⟩

end EulerianLE.Lockstep

namespace EulerianLE.Inline
open Stretch Lockstep
variable {G : Network} {ids : G.V → ℕ} {Y : G.V → Type}

abbrev Ref (ids : G.V → ℕ) := roundsAlg G ids (IDmax G ids+1)
abbrev tailAlg (B : Algorithm G.V G.deg (fun _ => Outcome) Y) : Algorithm G.V G.deg (CIO G) Y :=
  fun v x => B v (vote x.1)
abbrev firstTag (ids : G.V → ℕ) (B : Algorithm G.V G.deg (fun _ => Outcome) Y) := compTag (Ref ids) (tailAlg B) (dummyInput G)
abbrev secondTag (ids : G.V → ℕ) (B : Algorithm G.V G.deg (fun _ => Outcome) Y) := compTag (program1Alg G ids) B (fun _ => ())

variable (B : Algorithm G.V G.deg (fun _ => Outcome) Y)

inductive Paired (ids : G.V → ℕ) (v : G.V) :
    ((finalRef ids v).State ⊕ Σ o, (tailAlg B v o).State) → ((actual ids v).State ⊕ Σ o, (B v o).State) → Prop where
  | left {s t} : Bind ids (IDmax G ids+1) v s t → Paired ids v (.inl s) (.inl t)
  | right (o) (s) : Paired ids v (.inr ⟨o,s⟩) (.inr ⟨vote o.1,s⟩)

def Front {α β : Type} : α ⊕ β → Prop
  | .inl _ => True
  | .inr _ => False

variable {B}
private theorem inPrefix (g : G.IsEulerian) (inj : Function.Injective ids)
    (σ : Run _ (firstTag ids B)) {t v s} (hs : (σ.cfg t).status v = .running (.inl s)) : Seen ids (IDmax G ids+1) v s := by
  obtain ⟨α,_,fair,_,_,fwd⟩ := visit (B := tailAlg B) (prefixesStop g inj _ le_rfl) (x := dummyInput G) rfl σ
  obtain ⟨n,h⟩ := fwd t; have ha := h.status v; rw [hs] at ha; exact ⟨α,n,fair,ha⟩

def tailBridge (g : G.IsEulerian) (inj : Function.Injective ids) (B : Algorithm G.V G.deg (fun _ => Outcome) Y) :
    Bridge (firstTag ids B) (secondTag ids B) where
  rel := Paired B ids
  out := fun _ o => o
  front := fun _ s => Front s
  left := fun _ _ => Store.fresh (.none,[])
  right := fun _ _ => Store.fresh (.none,[])
  start := fun _ => .left (initial _ _)
  finite := by
    intro σ; have fa := prefixesStop g inj _ le_rfl
    have pa := (fa.sep (tailAlg B) _ rfl σ).1
    obtain ⟨t,off⟩ := projected (fa.halt _ rfl) (firstValid (Projected.replay pa))
    refine ⟨t,?_⟩; intro u le v s hs front ev
    cases s with
    | inr => contradiction
    | inl a => have no := off u le; simp [Projected.events,Projected.keep,ev,hs] at no
  rule := by
    intro σ n v s t hs r
    cases r with
    | @left s t r =>
      have hit := inPrefix g inj σ hs
      have h := choose g inj _ le_rfl hit r
      change Fits (Paired B ids v) _ _ _ _ (((finalRef ids v).comp (tailAlg B v)).step (.inl s))
        (((actual ids v).comp (B v)).step (.inl t))
      simp only [NodeProg.comp]
      change Choice _ _ _ _ _ ((finalRef ids v).step s) at h
      generalize e : (finalRef ids v).step s = i at h ⊢
      have step : (actual ids v).step t = RunState.step progOut t := rfl
      rw [step]
      cases h with
      | together eq h => rw [eq]; exact .tau (.left h)
      | skip eq h => rw [eq]; exact .skip trivial (.left h)
      | send _ eq h => rw [eq]; exact .send ⟨rfl,trivial⟩ (.left h)
      | test _ eq h => rw [eq]; exact .test ⟨rfl,trivial⟩ .none (fun n i => .left (h n i))
      | pass hb => exact (hit.final g inj e hb.1).elim
      | halt _ _ eq => rw [eq]; exact .tau (.right _ _)
    | right o s =>
      simp only [Algorithm.progs,Algorithm.comp,NodeProg.comp,tailAlg]
      cases hi : (B v (vote o.1)).step s with
      | send => exact .send ⟨rfl,trivial⟩ (.right _ _)
      | tau => exact .tau (.right _ _)
      | complete => exact .done ⟨rfl,trivial⟩
      | test gs fl sc =>
        cases fl with
        | none => exact .test ⟨rfl,trivial⟩ .none (fun _ _ => .right _ _)
        | some s => exact .test ⟨rfl,trivial⟩ (.some (.right _ _)) (fun _ _ => .right _ _)

theorem composable (g : G.IsEulerian) (inj : Function.Injective ids) : IsComposable (program1Alg G ids) {fun _ => ()} := by
  constructor
  · intro x _ ρ _ v; obtain ⟨_,_,out,_⟩ := elect g inj ρ; exact ⟨_,out v⟩
  · intro Z B x hx ρ _ t v _
    have eq : x = fun _ => () := hx; subst x
    obtain ⟨σ,m,h⟩ := track (tailBridge g inj B) ρ
    obtain ⟨n,rfl⟩ := h.onto t
    obtain ⟨pa,pb⟩ := (prefixesStop g inj _ le_rfl).sep (tailAlg B) _ rfl σ
    rw [←(h.state n).observed σ n v]
    have st : Both (Paired B ids v) (fun o => o) ((σ.cfg n).status v) ((ρ.cfg (m n)).status v) := (h.state n).status v
    constructor
    · intro s hs; rw [hs] at st
      generalize e : (σ.cfg n).status v = val at st
      cases st with
      | running r => cases r; exact pb n v _ e
    · intro s hs; rw [hs] at st
      generalize e : (σ.cfg n).status v = val at st
      cases st with
      | running r => cases r; exact pa n v _ e

end EulerianLE.Inline

open EulerianLE

theorem solution (G : Network) (hG : G.IsEulerian) (ids : G.V → ℕ)
    (hid : Function.Injective ids) :
    (∀ (ρ₁ : Run ((program1Alg G ids).progs fun _ => ()) (stdTag _))
        (ρ₂ : Run ((roundsAlg G ids (IDmax G ids + 1)).progs (dummyInput G)) (stdTag _)),
        IsFair ρ₁ → IsFair ρ₂ → SameSeq ρ₁.schedTrace ρ₂.schedTrace →
        SameSeq (ρ₁.extTrace (α := fun v => Store (G.deg v)) fun v st => program1Store (ids v) (G.deg v) st)
          (ρ₂.extTrace (α := fun v => Store (G.deg v)) fun v st =>
            roundsStore (ids v) (G.deg v) (IDmax G ids + 1) (dummyInput G v) st)) ∧
    (∀ ρ : Run ((program1Alg G ids).progs fun _ => ()) (stdTag _), IsFair ρ →
      ∀ v, ρ.CompletesWith v (if ids v = IDmax G ids then .leader else .nonLeader)) ∧
    IsComposable (program1Alg G ids) {fun _ => ()} := by
  refine ⟨?_,?_,Inline.composable hG hid⟩
  · intro ρ₁ ρ₂ _ _ same; exact Lockstep.equivalence (Inline.bridge hG hid) ρ₁ ρ₂ same
  · intro ρ _; obtain ⟨_,_,out,_⟩ := Inline.elect hG hid ρ; exact out
