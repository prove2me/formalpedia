-- Prove2me | solution 1 for EulerianLE.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-11T18:43:24.267288+00:00
-- url     : https://prove2.me/submissions/7956509a-4c7a-4413-9aef-97f196bc7cd4

import Mathlib
import Definitions.hex_62.hex_a1.Def_EulerianLE_IsComposable
import Definitions.hex_01.hex_35.Def_EulerianLE_LReach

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

private theorem asleepStep (e : Event G) (h : c.step tag e = some z) (v : G.V) :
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

private theorem opCount {c z : LConfig P} (op : c.opStep = some z) (i : Fin deg) :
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
      rcases opCount op i with eq|⟨inc,touch⟩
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

private theorem fireSame (gs : List (Guard deg)) (k : Nat) (shrink : ∀ i, thin i ≤ full i)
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

theorem enabledInA (h2 : ∀ v, LocalCond2 (A v (x v)) d) (h3 : ∀ v, LocalCond3 (A v (x v)))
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
        have hf := PhaseSeparation.sameTestInA A B x ρ h2 h3 t v hc hi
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
    (h2 : ∀ v, LocalCond2 (A v (x v)) d) (h3 : ∀ v, LocalCond3 (A v (x v)))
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
    · obtain ⟨hc,s,hs⟩ := enabledInA h2 h3 (r.matchesAt t) v h
      have he := SchedulerGate.nextOp ρ t v hc
      have := tail t le_rfl; simp [events,keep,he,hs] at this
    · have hp := SchedulerGate.opPossible (tag := stdTag _) (c := r.state t) v
      cases eq : (r.state t).step (stdTag _) (.op v) <;> simp_all

noncomputable def standalone (r : Replay A B x ρ) (fair : IsFair ρ)
    (h2 : ∀ v, LocalCond2 (A v (x v)) d) (h3 : ∀ v, LocalCond3 (A v (x v))) : Run (A.progs x) (stdTag _) where
  cfg n := r.state (PulseProjection.start (events A B x ρ) n)
  ev := PulseProjection.kept (events A B x ρ)
  start := r.start
  next t := by
    have h := PulseProjection.runNext _ _ r.silent (fun c => c.step (stdTag _)) r.move (terminal r fair h2 h3) t
    cases he : PulseProjection.kept (events A B x ρ) t <;> simpa only [he] using h

theorem standFair (r : Replay A B x ρ) (fair : IsFair ρ)
    (h2 : ∀ v, LocalCond2 (A v (x v)) d) (h3 : ∀ v, LocalCond3 (A v (x v))) : IsFair (standalone r fair h2 h3) := by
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
  let α := standalone r fair h2 h3
  obtain ⟨n,_,hl,hu⟩ := PulseProjection.cover (events A B x ρ) (n := 0) (t := t) (Nat.zero_le _)
  have align : r.state t = α.cfg n := PulseProjection.inBlock _ _ r.silent hl hu
  have hd := (r.matchesAt t).status v; rw [hb] at hd; change (r.state t).status v = .completed bs.1 at hd
  have no (i : Fin (G.deg v)) : Phase.first ∉ (ρ.cfg t).queue ⟨v,i⟩ := by
    intro hm; have hot := (r.matchesAt t).retained ⟨v,i⟩ hm
    rw [align] at hot hd
    have empty := QuietExit.emptyAfter α (term x hx α (standFair r fair h2 h3)) h1 n ⟨v,i⟩ hd
    simp [empty] at hot
  intro hm; unfold Config.observed at hm; repeat' split at hm
  all_goals first | contradiction | exact no _ (List.mem_of_mem_take hm)

end Projected
end EulerianLE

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
variable (h2 : ∀ v, LocalCond2 (A v (x v)) d) (h3 : ∀ v, LocalCond3 (A v (x v)))

include h2 h3 in
private theorem quiet {t : ℕ} (m : Matches A B x (ρ.cfg t) a) (hc : (ρ.cfg t).Quiet) : a.Quiet := by
  intro w; cases he : a.enabled w with
  | false => rfl
  | true => have h := (enabledInA h2 h3 m w he).1; simp [hc w] at h

private def StepOK (c' : CC A B x) (a : AC A x) : Option (Event G) → Prop
  | none => Matches A B x c' a
  | some e => ∃ a', a.step (stdTag _) e = some a' ∧ Matches A B x c' a'

include h2 h3 in
private theorem wakeOK {t} (m : Matches A B x (ρ.cfg t) a) (v : G.V) {z}
    (step : (ρ.cfg t).step (compTag A B x) (.wake v) = some z) :
    StepOK z a (keep A B x (ρ.cfg t) (some (.wake v))) := by
  cases hc : (ρ.cfg t).status v <;> simp [Config.step,hc] at step
  obtain ⟨hq,rfl⟩ := step
  have ha := (asleep m v).mpr hc
  refine ⟨_,by simp [Config.step,ha,quiet h2 h3 m hq] <;> rfl,?_⟩
  exact statusUpdate m rfl (by simp [hc,Front])

include h2 h3 in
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
      simp only [keep,hh,StepOK]; refine ⟨_,by simp [Config.step,ha,quiet h2 h3 m hq] <;> rfl,?_⟩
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

include h2 h3 in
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
      rw [lens]; exact PhaseSeparation.sameTestInA A B x ρ h2 h3 t v hs hi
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
          have no := PhaseSeparation.noBObservedInA A B x ρ h2 h3 t v hs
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

include h2 h3 in
private theorem each {t} (m : Matches A B x (ρ.cfg t) a) : StepOK (ρ.cfg (t+1)) a (events A B x ρ t) := by
  have step := ρ.next t
  cases he : ρ.ev t with
  | none => rw [he] at step; simpa [events,he,keep,StepOK,step.1] using m
  | some e =>
    rw [he] at step; simp only [events,he]
    cases e with
    | wake v => exact wakeOK h2 h3 m v step
    | deliver p => exact deliverOK h2 h3 m p step
    | op v =>
      cases hs : (ρ.cfg t).status v with
      | asleep | completed => simp [Config.step,hs] at step
      | running st => cases st with
        | inl s => exact aOp h2 h3 m v hs step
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
      have ok := each h2 h3 ih
      cases he : events A B x ρ t with
      | none => simpa only [simulate,he] using (show Matches A B x (ρ.cfg (t+1)) _ from by simpa [he,StepOK] using ok)
      | some e => rw [he] at ok; obtain ⟨z,hz,hm⟩ := ok; simpa only [simulate,he,hz,Option.getD_some] using hm
  refine ⟨simulate ρ,rfl,inv,?_,?_⟩
  · intro t e he; have ok := each h2 h3 (inv t); rw [he] at ok; obtain ⟨z,hz,_⟩ := ok
    simp only [simulate,he,hz,Option.getD_some]
  · intro t he; simp only [simulate,he]

end EulerianLE.Projected

open EulerianLE

theorem solution {G : Network} {In O₁ : G.V → Type} (A : Algorithm G.V G.deg In O₁)
    (I : Set (∀ v, In v)) (hT : TerminatesOn A I) (d : ℕ)
    (h1 : ∀ x ∈ I, ∀ u, LocalCond1 (A u (x u)))
    (h2 : ∀ x ∈ I, ∀ u, LocalCond2 (A u (x u)) d)
    (h3 : ∀ x ∈ I, ∀ u, LocalCond3 (A u (x u))) : IsComposable A I := by
  refine ⟨hT,?_⟩; intro O₂ B x hx ρ fair t v _
  exact ⟨fun _ hb => Projected.noAInB (Projected.replay (h2 x hx) (h3 x hx)) fair hx hT (h1 x hx)
    (h2 x hx) (h3 x hx) t v hb, fun _ ha => PhaseSeparation.noBObservedInA A B x ρ (h2 x hx) (h3 x hx) t v ha⟩
