-- Prove2me | solution 1 for EulerianLE.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T05:20:27.419608+00:00
-- url     : https://prove2.me/submissions/f2958ed0-3313-44cb-a748-5ddc7d12633a

import Definitions.hex_70.hex_c5.Def_EulerianLE_Run

import Definitions.hex_62.hex_a1.Def_EulerianLE_IsComposable

import Std

import Definitions.hex_01.hex_35.Def_EulerianLE_LReach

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

private theorem excludes (past : ProjectB.Past (R ρ)) (fair : IsFair (R ρ)) {J : Set (∀ v, X v)} (hB : IsComposable B J) (hy : y ∈ J) (t : ℕ) (v : G.V) :
    (∀ s, (ρ.cfg t).status v = .running (.inr s) → Phase.first ∉ (ρ.cfg t).observed v) ∧
    (∀ s, (ρ.cfg t).status v = .running (.inl s) → Phase.second ∉ (ρ.cfg t).observed v) := by
  obtain ⟨β,bf,visit⟩ := suffixVisit pa pb agree past fair; obtain ⟨n,hat⟩ := visit t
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
                          · intro _ _; exact PureA.ofComposable hB hy β bf n v _ hb
               | inr c => simp [hs,MachineProjection.stat,forget,Reassociate.forget] at proj
                          constructor
                          · intro _ _; exact PureB.ofComposable hB hy β bf n v _ hb
                          · intro a h; rw [←proj] at h; cases h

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

open EulerianLE

theorem solution {G : Network} {In O₁ O₂ : G.V → Type} (A : Algorithm G.V G.deg In O₁)
    (B : Algorithm G.V G.deg O₁ O₂) (I : Set (∀ v, In v)) (J : Set (∀ v, O₁ v))
    (hA : IsComposable A I)
    (hAJ : ∀ x ∈ I, ∀ ρ : Run (A.progs x) (stdTag _), IsFair ρ → ∀ y, ρ.Outputs y → y ∈ J)
    (hB : IsComposable B J) : IsComposable (A.comp B) I := CompositionClosure.closure hA hAJ hB
