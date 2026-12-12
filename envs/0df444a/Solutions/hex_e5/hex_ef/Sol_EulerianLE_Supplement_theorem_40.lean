-- Prove2me | solution 1 for EulerianLE.Supplement.theorem_40
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T05:25:34.710112+00:00
-- url     : https://prove2.me/submissions/ee4d78cf-0fb5-4c2c-9ccb-191ace308c2a

import Mathlib
import Definitions.hex_ab.hex_cf.Def_EulerianLE_Supplement_IsOrientedRing
import Definitions.hex_40.hex_a9.Def_EulerianLE_Supplement_orProtocol
import Definitions.hex_70.hex_c5.Def_EulerianLE_Run
import Definitions.hex_01.hex_35.Def_EulerianLE_LReach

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

namespace EulerianLE.ProgramRank
variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}

def Falling {d O} (p : NodeProg d O) (r : p.State → ℕ) := ∀ s, match p.step s with
  | .send _ n | .tau n => r n < r s
  | .test _ fl sc => (∀ n ∈ fl, r n < r s) ∧ ∀ j i, r (sc j i) < r s
  | .complete _ => True

def total {α : Type} [Fintype α] {β : α → Type} (score : ∀ i, β i → ℕ) (x : ∀ i, β i) := ∑ i, score i (x i)

theorem changed {α : Type} [Fintype α] [DecidableEq α] {β : α → Type} (score : ∀ i, β i → ℕ) (x : ∀ i, β i) (i : α) (z : β i) :
    total score (Function.update x i z) + score i (x i) = total score x + score i z := by
  have eq : (fun j => score j (Function.update x i z j)) = Function.update (fun j => score j (x j)) i (score i z) := by
    funext j; by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]
  unfold total; simp_rw [show (∑ j, score j (Function.update x i z j)) = ∑ j, Function.update (fun j => score j (x j)) i (score i z) j from congrArg (fun f : α → ℕ => ∑ j, f j) eq]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),← Finset.sum_erase_add _ (fun j => score j (x j)) (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]; omega

variable (rank : ∀ v, (P v).State → ℕ)
private def points (v : G.V) : Status (P v).State (Out v) → ℕ
  | .asleep => 2 * rank v (P v).init + 3
  | .running s => 2 * rank v s + 2
  | .completed _ => 0

/-- Every op spends at least two points; a send creates only one transit point.
A delivery spends a transit point, and a wake spends one local point. -/
def potential (c : Config G P) := total (points rank) c.status + total (fun _ : G.Port => @List.length Phase) c.transit

theorem decreases (fall : ∀ v, Falling (P v) (rank v)) (tag : Tag P) : FiniteScheduler.Decreases tag (potential rank) := by
  intro c e z leg
  let len := fun _ : G.Port => @List.length Phase
  have run {v s n} (hs : c.status v = .running s) (lt : rank v n < rank v s) :
      total (points rank) (Function.update c.status v (.running n)) + 2 ≤ total (points rank) c.status := by
    have h := changed (points rank) c.status v (.running n); rw [hs] at h; simp only [points] at h; omega
  cases e with
  | wake v => cases hs : c.status v <;> simp [Config.step,hs] at leg
              obtain ⟨_,rfl⟩ := leg; have h := changed (points rank) c.status v (.running (P v).init)
              rw [hs] at h; simp only [points] at h; dsimp only [potential, Config.status, Config.transit]; omega
  | deliver p => cases ht : c.transit p with
    | nil => simp [Config.step,ht] at leg
    | cons a tl => simp [Config.step,ht] at leg; obtain ⟨_,rfl⟩ := leg
                   have h := changed len c.transit p tl; simp only [ht,len,List.length_cons] at h; dsimp only [potential, Config.status, Config.transit]; omega
  | op v => cases hs : c.status v with
    | asleep | completed => simp [Config.step,hs] at leg
    | running s => have f := fall v s; cases hi : (P v).step s with
      | complete o => simp [Config.step,hs,hi] at leg; subst z
                      have h := changed (points rank) c.status v (.completed o); rw [hs] at h; simp only [points] at h; dsimp only [potential, Config.status, Config.transit]; omega
      | tau n => simp [Config.step,hs,hi] at leg; subst z; have h := run hs (n := n) (by simpa [hi] using f); dsimp only [potential, Config.status, Config.transit]; omega
      | send i n => simp [Config.step,hs,hi] at leg; subst z; have h := run hs (n := n) (by simpa [hi] using f)
                    let p := G.link ⟨v,i⟩; have tr := changed len c.transit p (c.transit p ++ [tag v s]); simp only [p,len,List.length_append,List.length_singleton] at tr; dsimp only [potential, Config.status, Config.transit]; omega
      | test gs fl sc => rw [hi] at f; cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl with
          | none => simp [Config.step,hs,hi,hf] at leg
          | some n => simp [Config.step,hs,hi,hf] at leg; subst z; have h := run hs (f.1 n (by simp)); dsimp only [potential, Config.status, Config.transit]; omega
        | some a => obtain ⟨j,g,i⟩ := a; have h := run hs (f.2 j i); cases ht : g.take <;> simp [Config.step,hs,hi,hf,ht] at leg <;> subst z <;> dsimp only [potential, Config.status, Config.transit] <;> omega

end EulerianLE.ProgramRank

namespace EulerianLE.Supplement.RingRank

def initHeight : P9 → ℕ
  | .l2 => 5 | .l3 => 4 | .l4 => 3 | .l5 => 2 | .l6 => 1
  | .l8 => 6 | .l9 => 5 | .l11 | .l16 => 4 | .l12 | .l17 => 3 | .l13 | .l18 => 2 | .l14 | .l19 => 1

def partHeight : P10 → ℕ
  | .l1 => 8 | .l3 => 7 | .l5 | .l16 => 6 | .l6 | .l17 => 5
  | .l8 | .l12 => 4 | .l9 | .l13 => 3 | .l10 | .l14 => 2
  | .l18 => 4 | .l19 => 3 | .l21 => 7 | .l22 => 6 | .l23 => 5 | .l24 => 4 | .l25 => 3

private theorem notInNone {α : Type} (s : α) : s ∉ (none : Option α) := by
  intro h; cases h

private theorem initiator {d} (cw ccw : Fin d) (b : Bool) : ProgramRank.Falling (program9 cw ccw b) initHeight := by
  intro s; cases s <;> simp [program9,initHeight]
  all_goals try apply And.intro
  all_goals first | (intro n hn; exact (notInNone n hn).elim) | (intro j i; by_cases hj : j = 0 <;> simp [hj])

private theorem participant {d} (cw ccw : Fin d) (b : Bool) : ProgramRank.Falling (program10 cw ccw b) partHeight := by
  intro s; cases b <;> cases s <;> simp [program10,partHeight]
  all_goals try apply And.intro
  all_goals first | (intro n hn; exact (notInNone n hn).elim) | (intro j i; by_cases hj : j = 0 <;> simp [hj])

/-- The rank applies to every run, not just the chosen maximal scheduler. -/
theorem hasRank (G : Network) (n : ℕ) (hn : 0 < n) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v)) (b : Fin n → Bool) :
    let P := orProtocol G n hn e cw ccw b
    ∃ μ, FiniteScheduler.Decreases (stdTag P) μ := by
  let P := orProtocol G n hn e cw ccw b
  have ex (v : G.V) : ∃ r : (P v).State → ℕ, ProgramRank.Falling (P v) r := by
    let Ranked (Q : NodeProg (G.deg v) OrOut) := ∃ r : Q.State → ℕ, ProgramRank.Falling Q r
    by_cases hv : e.symm v = ⟨0,hn⟩
    · have eq : P v = program9 (cw v) (ccw v) (b (e.symm v)) := if_pos hv
      exact (congrArg Ranked eq).mpr ⟨initHeight,initiator (cw v) (ccw v) (b (e.symm v))⟩
    · have eq : P v = program10 (cw v) (ccw v) (b (e.symm v)) := if_neg hv
      exact (congrArg Ranked eq).mpr ⟨partHeight,participant (cw v) (ccw v) (b (e.symm v))⟩
  choose rank fall using ex
  exact ⟨_,ProgramRank.decreases rank fall _⟩

theorem fairRun (G : Network) (n : ℕ) (hn : 0 < n) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v)) (b : Fin n → Bool) :
    ∃ ρ : Run (orProtocol G n hn e cw ccw b) (stdTag _), IsFair ρ := by
  obtain ⟨μ,rank⟩ := hasRank G n hn e cw ccw b
  exact ⟨FiniteScheduler.maximal _,FiniteScheduler.fair _ rank⟩

end EulerianLE.Supplement.RingRank

namespace EulerianLE.Supplement.RingLocalCounts

/-- A local annotation gives the exact four counters and, after a successful
peek, which of the two subsequent receives is already enabled. -/
inductive Held | no | fromCW | fromCCW deriving DecidableEq
structure Counts where
  cwOut : Nat
  ccwOut : Nat
  cwIn : Nat
  ccwIn : Nat
  held : Held := .no

def empty : Counts := ⟨0,0,0,0,.no⟩
def finalCounts : OrOut → Counts
  | .zero => ⟨2,0,2,0,.no⟩
  | .one _ => ⟨1,1,1,1,.no⟩

def a9 : P9 → Counts
  | .l2 | .l8 => empty
  | .l3 => ⟨0,1,0,0,.no⟩
  | .l4 => ⟨0,1,0,1,.no⟩
  | .l5 | .l18 => ⟨1,1,0,1,.no⟩
  | .l6 | .l19 => finalCounts (.one true)
  | .l9 => ⟨1,0,0,0,.no⟩
  | .l11 => ⟨1,0,0,0,.fromCW⟩
  | .l12 => ⟨1,0,1,0,.no⟩
  | .l13 => ⟨2,0,1,0,.no⟩
  | .l14 => finalCounts .zero
  | .l16 => ⟨1,0,0,0,.fromCCW⟩
  | .l17 => ⟨1,0,0,1,.no⟩

def a10 : P10 → Counts
  | .l1 => empty
  | .l3 => ⟨0,0,0,0,.fromCW⟩
  | .l5 | .l16 => ⟨0,0,1,0,.no⟩
  | .l6 => ⟨1,0,1,0,.no⟩
  | .l8 => ⟨1,0,1,0,.fromCW⟩
  | .l9 => ⟨1,0,2,0,.no⟩
  | .l10 => finalCounts .zero
  | .l12 => ⟨1,0,1,0,.fromCCW⟩
  | .l13 => ⟨1,0,1,1,.no⟩
  | .l18 => ⟨0,1,1,1,.no⟩
  | .l14 | .l19 | .l25 => finalCounts (.one true)
  | .l17 => ⟨0,1,1,0,.no⟩
  | .l21 => ⟨0,0,0,0,.fromCCW⟩
  | .l22 => ⟨0,0,0,1,.no⟩
  | .l23 => ⟨0,1,0,1,.no⟩
  | .l24 => ⟨0,1,1,1,.no⟩

variable {d : ℕ} (cw ccw : Fin d) {P : NodeProg d OrOut}
def ann (m : P.State → Counts) : Status P.State OrOut → Counts
  | .asleep => empty | .running s => m s | .completed o => finalCounts o

def Holds (m : P.State → Counts) (c : LConfig P) : Prop :=
  let a := ann (P := P) m c.status
  c.sent cw = a.cwOut ∧ c.sent ccw = a.ccwOut ∧ c.consumed ccw = a.cwIn ∧ c.consumed cw = a.ccwIn ∧
  match a.held with
  | .no => True | .fromCW => 0 < c.queue ccw | .fromCCW => 0 < c.queue cw

theorem single (p : Fin d) (take : Bool) (q : Fin d → Nat) :
    (Guard.mk 1 {p} take).select q = if q p = 0 then none else some p := by
  unfold Guard.select; split
  · apply List.find?_eq_none.mpr; intro i _; by_cases h : i = p <;> simp_all
  · cases h : (List.finRange d).find? _ with
    | none => have f := List.find?_eq_none.mp h p (List.mem_finRange p); simp_all
    | some i => have f := List.find?_some h; simp at f; rw [f.1]

private theorem delivery {m : P.State → Counts} (c : LConfig P) (i : Fin d) (ih : Holds cw ccw m c) :
    Holds cw ccw m {c with queue := Function.update c.queue i (c.queue i + 1)} := by
  unfold Holds at ih ⊢
  dsimp only at ih ⊢
  refine ⟨ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,?_⟩
  have h := ih.2.2.2.2
  cases hg : (ann (P := P) m c.status).held <;> simp [hg] at h ⊢
  all_goals simp only [Function.update_apply]; split <;> simp_all

private theorem reach {m : P.State → Counts} (init : m P.init = empty)
    (next : ∀ c z : LConfig P, Holds cw ccw m c → c.opStep = some z → Holds cw ccw m z)
    (c : LConfig P) (hc : LReach P c) : Holds cw ccw m c := by
  induction hc with
  | refl => simp [Holds,LConfig.init,ann,empty]
  | tail _ step ih => cases step with
    | op _ h => exact next _ _ ih h
    | wake hs => simpa [Holds,ann,init,hs] using ih
    | deliver i _ => exact delivery cw ccw _ i ih

set_option maxHeartbeats 1200000 in
theorem reach9 (ne : cw ≠ ccw) (b : Bool) (c : LConfig (program9 cw ccw b)) (hc : LReach _ c) : Holds cw ccw a9 c := by
  apply reach cw ccw (c := c) (m := a9) _ _ hc
  · cases b <;> rfl
  · intro c z h op
    cases hs : c.status with
    | asleep | completed => simp [LConfig.opStep,hs] at op
    | running s =>
      change P9 at s
      cases s <;> by_cases hr : c.queue ccw = 0 <;> by_cases hl : c.queue cw = 0 <;>
        simp [LConfig.opStep,hs,program9,fireFrom,recvAt,peekAt,single,hr,hl] at op
      all_goals cases op <;> simp_all [Holds,ann,a9,empty,finalCounts,Function.update,Ne.symm ne] <;> omega

set_option maxHeartbeats 1200000 in
theorem reach10 (ne : cw ≠ ccw) (b : Bool) (c : LConfig (program10 cw ccw b)) (hc : LReach _ c) : Holds cw ccw a10 c := by
  apply reach cw ccw (c := c) (m := a10) _ _ hc
  · rfl
  · intro c z h op
    cases hs : c.status with
    | asleep | completed => simp [LConfig.opStep,hs] at op
    | running s =>
      change P10 at s
      cases b <;> cases s <;> by_cases hr : c.queue ccw = 0 <;> by_cases hl : c.queue cw = 0 <;>
        simp [LConfig.opStep,hs,program10,fireFrom,recvAt,peekAt,single,hr,hl] at op
      all_goals cases op <;> simp_all [Holds,ann,a10,empty,finalCounts,Function.update,Ne.symm ne] <;> omega

end EulerianLE.Supplement.RingLocalCounts

namespace EulerianLE.Supplement.RingTerminalTable

/-- Counts across one cut of an oriented ring, clockwise and counterclockwise. -/
abbrev Cut := Fin 3 × Fin 3
inductive Gate | cw | ccw | either | done deriving DecidableEq, Repr
structure Row where
  sendCW : ℕ
  sendCCW : ℕ
  recvCW : ℕ
  recvCCW : ℕ
  gate : Gate
  deriving DecidableEq, Repr

def initiator : List Row := [⟨0,1,0,0,.ccw⟩,⟨1,1,0,1,.cw⟩,⟨1,0,0,0,.either⟩,⟨2,0,1,0,.cw⟩,⟨2,0,2,0,.done⟩,⟨1,1,1,1,.done⟩]
def participant : List Row := [⟨0,0,0,0,.either⟩,⟨1,0,1,0,.either⟩,⟨0,1,1,0,.ccw⟩,⟨0,1,0,1,.cw⟩,⟨2,0,2,0,.done⟩,⟨1,1,1,1,.done⟩]

/-- At a terminal node all incoming sends have arrived. Excess over the
consumed count is permitted only on an input not selected by a blocking gate. -/
def allows (rows : List Row) (x y : Cut) (unfinished : Bool) : Bool := rows.any fun s =>
  (unfinished == decide (s.gate ≠ .done)) && (y.1.val == s.sendCW) && (x.2.val == s.sendCCW) &&
  decide (s.recvCW ≤ x.1.val) && decide (s.recvCCW ≤ y.2.val) &&
  (x.1.val == s.recvCW || (decide (s.gate ≠ .cw) && decide (s.gate ≠ .either))) &&
  (y.2.val == s.recvCCW || (decide (s.gate ≠ .ccw) && decide (s.gate ≠ .either)))

private def ix (p : Cut) := 3*p.1.val+p.2.val

/-- An inductive set of possible boundary pairs for a path starting with
one initiator, then passing any number of participants. The flag is true
when at least one visited node is unfinished. -/
private def safe (x y : Cut) (flag : Bool) : Bool := match ix x, flag with
  | 0,true => ix y == 3
  | 1,true => [0,4,5].contains (ix y)
  | 3,true => [0,4,5,6,7,8].contains (ix y)
  | 4,false | 7,false => [4,5].contains (ix y)
  | 6,false => [4,5,6,7,8].contains (ix y)
  | 4,true | 6,true | 7,true => ix y == 0
  | _,_ => false

set_option maxRecDepth 10000 in
private theorem start_ok : ∀ x y f, allows initiator x y f = true → safe x y f = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem forward_ok : ∀ x y z f g, safe x y f = true → allows participant y z g = true → safe x z (f || g) = true := by decide

private theorem closed_ok : ∀ x, safe x x true = false := by decide

/-- Any closed walk consistent with the local terminal rows has no unfinished
node, independently of ring size and of which input bit was used at each node. -/
theorem allDone (n : ℕ) (cut : ℕ → Cut) (unfinished : ℕ → Bool)
    (start : allows initiator (cut 0) (cut 1) (unfinished 0) = true)
    (through : ∀ i, i < n → allows participant (cut (i+1)) (cut (i+2)) (unfinished (i+1)) = true)
    (wrap : cut (n+1) = cut 0) : ∀ i, i ≤ n → unfinished i = false := by
  let flag : ℕ → Bool := Nat.rec (unfinished 0) (fun j prev => prev || unfinished (j+1))
  have step (j : ℕ) (hj : j ≤ n) : safe (cut 0) (cut (j+1)) (flag j) = true := by
    induction j with
    | zero => exact start_ok _ _ _ start
    | succ j ih => exact forward_ok _ _ _ _ _ (ih (by omega)) (through j (by omega))
  have last := step n le_rfl; rw [wrap] at last
  have no : flag n = false := by cases h : flag n with
                                 | false => rfl
                                 | true => rw [h,closed_ok] at last; contradiction
  have every (k : ℕ) (h : flag k = false) : ∀ i, i ≤ k → unfinished i = false := by
    induction k with
    | zero =>
      intro i hi
      have eq : i = 0 := by omega
      subst i
      exact h
    | succ k ih => change (flag k || unfinished (k+1)) = false at h
                   simp at h; intro i hi; rcases Nat.lt_or_eq_of_le hi with lt|rfl
                   · exact ih h.1 i (by omega)
                   · exact h.2
  exact every n no

end EulerianLE.Supplement.RingTerminalTable

namespace EulerianLE.Supplement.RingLocalTerminal
open RingLocalCounts RingTerminalTable

variable {d : ℕ} (cw ccw : Fin d) {P : NodeProg d OrOut}

/-- A row is certified from the physical counters, not from the input bit.
Blocked receives constrain precisely the queues they would examine. -/
def Fits (c : LConfig P) (r : Row) : Prop :=
  c.sent cw = r.sendCW ∧ c.sent ccw = r.sendCCW ∧ c.consumed ccw = r.recvCW ∧ c.consumed cw = r.recvCCW ∧
  (c.status.isDone = false ↔ r.gate ≠ .done) ∧
  ((r.gate = .cw ∨ r.gate = .either) → c.queue ccw = 0) ∧ ((r.gate = .ccw ∨ r.gate = .either) → c.queue cw = 0)

theorem allowed {c : LConfig P} {rows : List Row} {x y : Cut}
    (outCW : y.1.val = c.sent cw) (outCCW : x.2.val = c.sent ccw)
    (inCW : x.1.val = c.consumed ccw + c.queue ccw) (inCCW : y.2.val = c.consumed cw + c.queue cw)
    (loc : ∃ row ∈ rows, Fits cw ccw c row) : allows rows x y (!c.status.isDone) = true := by
  obtain ⟨r,hr,h⟩ := loc; obtain ⟨s1,s2,r1,r2,flag,q1,q2⟩ := h
  apply List.any_eq_true.mpr; refine ⟨r,hr,?_⟩
  cases hg : r.gate <;> cases hd : c.status.isDone <;>
    simp_all [outCW,outCCW,inCW,inCCW]

private theorem oneOf (a : Row) (l : List Row) (p : Row → Prop) :
    (∃ r ∈ a :: l, p r) ↔ p a ∨ ∃ r ∈ l, p r := by
  constructor
  · rintro ⟨r,hr,hp⟩; rcases List.mem_cons.mp hr with h|h
    · exact .inl (h ▸ hp)
    · exact .inr ⟨r,h,hp⟩
  · rintro (h|⟨r,hr,hp⟩)
    · exact ⟨a,by simp,h⟩
    · exact ⟨r,List.mem_cons_of_mem a hr,hp⟩

set_option maxHeartbeats 1200000 in
/-- For Program 9, a successful peek keeps its selected queue nonempty until
consumed, so lines 11 and 16 cannot be blocked terminal configurations. -/
theorem terminal9 (ne : cw ≠ ccw) (b : Bool) (c : LConfig (program9 cw ccw b)) (reach : LReach _ c)
    (awake : c.status ≠ .asleep) (quiet : c.enabled = false) : ∃ r ∈ initiator, Fits cw ccw c r := by
  have inv := reach9 cw ccw ne b c reach
  simp only [initiator,oneOf]
  cases hs : c.status with
  | asleep => exact (awake hs).elim
  | completed o => cases o <;> simp_all [initiator,Fits,Holds,ann,finalCounts,Status.isDone]
  | running s => change P9 at s; cases s <;> by_cases hr : c.queue ccw = 0 <;> by_cases hl : c.queue cw = 0 <;>
      simp_all [initiator,Fits,Holds,ann,a9,RingLocalCounts.empty,finalCounts,Status.isDone,LConfig.enabled,program9,fireFrom,recvAt,peekAt,single]

set_option maxHeartbeats 1200000 in
/-- The analogous check for Program 10 includes both second-pulse peek arms. -/
theorem terminal10 (ne : cw ≠ ccw) (b : Bool) (c : LConfig (program10 cw ccw b)) (reach : LReach _ c)
    (awake : c.status ≠ .asleep) (quiet : c.enabled = false) : ∃ r ∈ participant, Fits cw ccw c r := by
  have inv := reach10 cw ccw ne b c reach
  simp only [participant,oneOf]
  cases hs : c.status with
  | asleep => exact (awake hs).elim
  | completed o => cases o <;> simp_all [participant,Fits,Holds,ann,finalCounts,Status.isDone]
  | running s => change P10 at s; cases s <;> by_cases hr : c.queue ccw = 0 <;> by_cases hl : c.queue cw = 0 <;>
      simp_all [participant,Fits,Holds,ann,a10,RingLocalCounts.empty,finalCounts,Status.isDone,LConfig.enabled,program10,fireFrom,recvAt,peekAt,single]

end EulerianLE.Supplement.RingLocalTerminal

namespace EulerianLE.Supplement.RingCut
open RingTerminalTable

/-- Form the same closed walk with the indexing used by the network: the
right boundary of the last vertex is the left boundary of the initiator. -/
theorem around {n : ℕ} (hn : 0 < n) (cut : Fin n → Cut) (flag : Fin n → Bool)
    (ok : ∀ i, allows (if i.val=0 then initiator else participant) (cut i) (cut (finRotate n i)) (flag i) = true) :
    ∀ i, flag i = false := by
  cases n with
  | zero => omega
  | succ k =>
    let idx (i : ℕ) : Fin (k+1) := if h : i < k+1 then ⟨i,h⟩ else 0
    have get {i} (h : i < k+1) : idx i = ⟨i,h⟩ := dif_pos h
    have nxt {i} (h : i ≤ k) : finRotate (k+1) (idx i) = idx (i+1) := by
      rw [get (by omega : i < k+1)]; rcases Nat.lt_or_eq_of_le h with hi|rfl
      · rw [finRotate_of_lt hi,get (by omega)]
      · rw [finRotate_last']; simp [idx]
    have localOK (i : ℕ) (hi : i ≤ k) := ok (idx i)
    have base := localOK 0 (Nat.zero_le k); rw [nxt (Nat.zero_le k)] at base
    have base' : allows initiator (cut (idx 0)) (cut (idx 1)) (flag (idx 0)) = true := by simpa [idx] using base
    have step (i : ℕ) (hi : i < k) := localOK (i+1) (by omega)
    have more (i : ℕ) (hi : i < k) : allows participant (cut (idx (i+1))) (cut (idx (i+2))) (flag (idx (i+1))) = true := by
      have s := step i hi; rw [nxt (by omega : i+1 ≤ k)] at s
      simpa only [get (by omega : i+1 < k+1),Nat.succ_ne_zero,if_false] using s
    have wrap : cut (idx (k+1)) = cut (idx 0) := by simp [idx]
    intro i; have res := allDone k (fun j => cut (idx j)) (fun j => flag (idx j)) base' more wrap i.val (by omega)
    simpa only [get i.isLt] using res

/-- Use counts on physical ports, not on pairs of vertices: this also covers
self-loops and the two-vertex ring with its parallel edges. -/
theorem physical {G : Network} {n : ℕ} {e : Fin n ≃ G.V} {cw ccw : ∀ v, Fin (G.deg v)}
    (ring : IsOrientedRing G n e cw ccw) (sent : G.Port → ℕ) (bound : ∀ p, sent p ≤ 2)
    (flag : Fin n → Bool)
    (ok : ∀ i, let v := e i; allows (if i.val=0 then initiator else participant)
      (⟨sent (G.link ⟨v,ccw v⟩),Nat.lt_succ_of_le (bound _)⟩,⟨sent ⟨v,ccw v⟩,Nat.lt_succ_of_le (bound _)⟩)
      (⟨sent ⟨v,cw v⟩,Nat.lt_succ_of_le (bound _)⟩,⟨sent (G.link ⟨v,cw v⟩),Nat.lt_succ_of_le (bound _)⟩) (flag i) = true) :
    ∀ i, flag i = false := by
  let count (p : G.Port) : Fin 3 := ⟨sent p,Nat.lt_succ_of_le (bound _)⟩
  let port (i : Fin n) : G.Port := ⟨e i,ccw (e i)⟩
  let cut (i : Fin n) : Cut := (count (G.link (port i)),count (port i))
  apply around ring.1 cut flag; intro i
  have fwd : G.link ⟨e i,cw (e i)⟩ = port (finRotate n i) := ring.2.2.2 i
  have back : G.link (port (finRotate n i)) = ⟨e i,cw (e i)⟩ := by rw [← fwd,G.link_involutive]
  change allows _ (cut i) (count (G.link (port (finRotate n i))),count (port (finRotate n i))) _ = true
  rw [back,← fwd]; exact ok i

end EulerianLE.Supplement.RingCut

namespace EulerianLE.Supplement.RingRowCount
open RingTerminalTable RingLocalTerminal

/-- All admissible rows send at most two pulses, and every *completed* row
sends exactly two. The bound is needed to form the finite cut alphabet. -/
private theorem rowFacts {r : Row} {q : Prop} [Decidable q] (h : r ∈ (if q then initiator else participant)) :
    r.sendCW ≤ 2 ∧ r.sendCCW ≤ 2 ∧ (r.gate = .done → r.sendCW + r.sendCCW = 2) := by
  by_cases hq : q <;> simp [hq,initiator,participant] at h <;> rcases h with h|h|h|h|h|h <;> subst r <;> decide

private theorem ports {d : ℕ} (two : d=2) (cw ccw i : Fin d) (dist : cw ≠ ccw) : i=cw ∨ i=ccw := by
  subst d; by_contra h
  have ne : cw.val ≠ ccw.val := fun e => dist (Fin.ext e)
  have n1 : i.val ≠ cw.val := fun e => h (.inl (Fin.ext e))
  have n2 : i.val ≠ ccw.val := fun e => h (.inr (Fin.ext e))
  omega

/-- Assemble the local terminal certificates. `x` supplies physical counters
and local queues; the link ledger `balance` already accounts for transit. -/
theorem count {G : Network} {n : ℕ} {e : Fin n ≃ G.V} {cw ccw : ∀ v, Fin (G.deg v)}
    (ring : IsOrientedRing G n e cw ccw) {P : ∀ v, NodeProg (G.deg v) OrOut}
    (x : ∀ v, LConfig (P v)) (sent : G.Port → ℕ) (out : ∀ v i, sent ⟨v,i⟩ = (x v).sent i)
    (balance : ∀ v i, sent (G.link ⟨v,i⟩) = (x v).consumed i + (x v).queue i)
    (rows : ∀ v, ∃ r ∈ (if (e.symm v).val=0 then initiator else participant), Fits (cw v) (ccw v) (x v) r) :
    (∑ p, sent p) = 2*n := by
  classical
  choose r mem fit using rows
  have facts v := rowFacts (mem v)
  have bound (p : G.Port) : sent p ≤ 2 := by
    obtain ⟨v,i⟩ := p; rw [out]; rcases ports (ring.2.1 v) (cw v) (ccw v) i (ring.2.2.1 v) with h|h
    · rw [h,(fit v).1]; exact (facts v).1
    · rw [h,(fit v).2.1]; exact (facts v).2.1
  let flag (i : Fin n) := !(x (e i)).status.isDone
  have closed : ∀ i, flag i = false := by
    apply RingCut.physical ring sent bound flag; intro i
    apply allowed (cw (e i)) (ccw (e i)) (c := x (e i))
    · exact out _ _
    · exact out _ _
    · exact balance _ _
    · exact balance _ _
    · refine ⟨r (e i),?_,fit (e i)⟩
      simpa only [e.symm_apply_apply] using mem (e i)
  have perNode (v : G.V) : (∑ i, sent ⟨v,i⟩) = 2 := by
    have done : (x v).status.isDone = true := by
      obtain ⟨i,rfl⟩ := e.surjective v
      simpa [flag] using closed i
    have gate : (r v).gate = .done := by
      by_contra ne; have f := (fit v).2.2.2.2.1.mpr ne; simp [done] at f
    have univ : (Finset.univ : Finset (Fin (G.deg v))) = {cw v,ccw v} := by
      ext i; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; exact ports (ring.2.1 v) _ _ _ (ring.2.2.1 v)
    rw [univ,Finset.sum_pair (ring.2.2.1 v),out,out,(fit v).1,(fit v).2.1]; exact (facts v).2.2 gate
  have card : Fintype.card G.V = n := by simpa using Fintype.card_congr e.symm
  simp [Network.Port,Fintype.sum_sigma,perNode,card,Nat.mul_comm]

end EulerianLE.Supplement.RingRowCount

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

namespace EulerianLE.Supplement.RingForty
open RingTerminalTable RingLocalTerminal

private theorem classify {G : Network} {n} (hn : 0 < n) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v))
    (b : Fin n → Bool) (v : G.V) (dist : cw v ≠ ccw v) : ∀ c : LConfig (orProtocol G n hn e cw ccw b v),
    LReach _ c → c.status ≠ .asleep → c.enabled = false →
    ∃ r ∈ (if (e.symm v).val=0 then initiator else participant), Fits (cw v) (ccw v) c r := by
  have eq : (e.symm v = ⟨0,hn⟩) ↔ (e.symm v).val = 0 := ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  let Cert (rows : List Row) (p : NodeProg (G.deg v) OrOut) := ∀ c : LConfig p,
    LReach p c → c.status ≠ .asleep → c.enabled = false → ∃ r ∈ rows, Fits (cw v) (ccw v) c r
  change Cert (if (e.symm v).val = 0 then initiator else participant) (orProtocol G n hn e cw ccw b v)
  by_cases hv : (e.symm v).val = 0
  · have hp : orProtocol G n hn e cw ccw b v = program9 (cw v) (ccw v) (b (e.symm v)) := if_pos (eq.mpr hv)
    rw [if_pos hv,hp]
    exact terminal9 (cw v) (ccw v) dist (b (e.symm v))
  · have hp : orProtocol G n hn e cw ccw b v = program10 (cw v) (ccw v) (b (e.symm v)) := if_neg (fun h => hv (eq.mp h))
    rw [if_neg hv,hp]
    exact terminal10 (cw v) (ccw v) dist (b (e.symm v))

private theorem stays {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}
    (ρ : Run P tag) (u : Nat) (idle : ∀ e, (ρ.cfg u).step tag e = none) (k : Nat) (le : u ≤ k) : ρ.cfg k = ρ.cfg u := by
  induction k,le using Nat.le_induction with
  | base => rfl
  | succ k _ ih => have z := ρ.next k; cases he : ρ.ev k with
                   | none => rw [he] at z; exact z.1.trans ih
                   | some e =>
                     rw [he] at z
                     change (ρ.cfg k).step tag e = some (ρ.cfg (k+1)) at z
                     rw [ih,idle e] at z
                     contradiction

/-- The cut certificate yields the communication count *at the idle time*;
a run cannot leave an idle configuration, so this is also the eventual count. -/
theorem communication (G : Network) (n : ℕ) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v))
    (hR : IsOrientedRing G n e cw ccw) (b : Fin n → Bool) :
    (∃ ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _), IsFair ρ) ∧
    ∀ ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _), IsFair ρ → ρ.SendsExactly (2 * n) := by
  refine ⟨RingRank.fairRun G n hR.1 e cw ccw b,?_⟩; intro ρ _
  obtain ⟨μ,rank⟩ := RingRank.hasRank G n hR.1 e cw ccw b
  obtain ⟨u,_,heu⟩ := FiniteScheduler.hitsIdle ρ rank 0
  have lu := ρ.next u; rw [heu] at lu; have idle := lu.2
  let c := ρ.cfg u
  have quiet : c.Quiet := by intro v; simpa [c,idle] using (SchedulerGate.opPossible (tag := stdTag _) (c := c) v).symm
  have awake (v : G.V) : c.status v ≠ .asleep := by
    intro hs; have h : c.step (stdTag _) (.wake v) = none := idle _; simp [Config.step,hs,quiet] at h
  have arrived (p : G.Port) : c.transit p = [] := by
    have h : c.step (stdTag _) (.deliver p) = none := idle _; cases hf : c.transit p <;> simp_all [Config.step]
  choose obs reach using LocalHistory.reachable ρ u
  let x (v : G.V) := LocalHistory.view c v (obs v)
  have dis (v : G.V) : (x v).enabled = false := by
    have q := quiet v; cases hs : c.status v with
    | asleep | completed => simp [x,LocalHistory.view,LConfig.enabled,hs]
    | running s => cases hi : (orProtocol G n hR.1 e cw ccw b v).step s <;> simpa [x,LocalHistory.view,LConfig.enabled,Config.enabled,hs,hi] using q
  have counted : (∑ p, c.sent p) = 2*n := by
    apply RingRowCount.count hR x c.sent (fun _ _ => rfl)
    · intro v i; have h := PulseAccounting.ledger ρ u ⟨v,i⟩
      change c.consumed _ + (c.queue _).length + (c.transit _).length = c.sent _ at h
      change c.sent (G.link ⟨v,i⟩) = c.consumed ⟨v,i⟩ + (c.queue ⟨v,i⟩).length
      simpa only [arrived,List.length_nil,Nat.add_zero] using h.symm
    · intro v; exact classify hR.1 e cw ccw b v (hR.2.2.1 v) (x v) (reach v) (awake v) (dis v)
  refine ⟨u,?_⟩; intro k hk; unfold Run.totalSent; rw [stays ρ u idle k hk]; exact counted

end EulerianLE.Supplement.RingForty

open EulerianLE EulerianLE.Supplement

theorem solution (G : Network) (n : ℕ) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v))
    (hR : IsOrientedRing G n e cw ccw) (b : Fin n → Bool) :
    (∃ ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _), IsFair ρ) ∧
    ∀ ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _), IsFair ρ → ρ.SendsExactly (2 * n) := RingForty.communication G n e cw ccw hR b
