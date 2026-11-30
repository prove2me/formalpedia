-- Prove2me | solution 1 for ETFA2017.irq_masking
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T01:26:22.674569+00:00
-- url     : https://prove2.me/submissions/9487dac7-e66b-4392-b620-a058c57d8ec2

import Definitions.hex_f2.hex_af.Def_CassandrasLafortune_Parallel
import Definitions.hex_9c.hex_67.Def_ETFA2017_Checker
import Definitions.hex_82.hex_21.Def_ETFA2017_IRQFigure


namespace CassandrasLafortune

open RamadgeWonham.Shared

variable {α A B C : Type}

private theorem fold_none (G : Generator α) (w : List α) :
    w.foldl (fun o e ↦ o.bind (G.δ e)) none = none := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

/-- Execute the first event, then continue from its successor if it exists. -/
theorem runFrom_cons (G : Generator α) (q : G.Q) (a : α) (w : List α) :
    G.runFrom q (a :: w) = (G.δ a q).bind (fun r ↦ G.runFrom r w) := by
  unfold Generator.runFrom
  simp only [List.foldl_cons, Option.bind_some]
  cases h : G.δ a q with
  | none => exact fold_none G w
  | some r => rfl

private theorem projected_cons {ε : Type} (G : Generator α) (f : ε → Option α)
    (q : G.Q) (e : ε) (w : List ε) :
    G.runFrom q ((e :: w).filterMap f) =
      (localStep G q (f e)).bind (fun r ↦ G.runFrom r (w.filterMap f)) := by
  cases h : f e <;> simp [h, localStep, runFrom_cons]

/-- Extending a trace by one event takes one step from the state reached by the prefix. -/
theorem run_append_event (G : Generator α) (w : List α) (a : α) :
    G.run (w ++ [a]) = (G.run w).bind (G.δ a) := by
  simp [Generator.run, Generator.runFrom, List.foldl_append]

/-- The product reaches a pair exactly when both projections reach the respective components. -/
theorem parallel_run_iff (G : Generator (A ⊕ C)) (H : Generator (B ⊕ C))
    (w : List (Event A B C)) (q : G.Q) (r : H.Q) :
    (parallel G H).run w = some (q, r) ↔
      G.run (w.filterMap Event.left) = some q ∧ H.run (w.filterMap Event.right) = some r := by
  suffices aux : ∀ (p : G.Q) (s : H.Q),
      (parallel G H).runFrom (p, s) w = some (q, r) ↔
        G.runFrom p (w.filterMap Event.left) = some q ∧
        H.runFrom s (w.filterMap Event.right) = some r from aux G.q0 H.q0
  induction w with
  | nil =>
    intro p s
    change some (p, s) = some (q, r) ↔ some p = some q ∧ some s = some r
    simp
  | cons e w ih =>
    intro p s
    rw [runFrom_cons (parallel G H) (p, s) e w, projected_cons G, projected_cons H]
    change ((do
      let p' ← localStep G p e.left
      let s' ← localStep H s e.right
      pure (p', s')) : Option (G.Q × H.Q)).bind _ = _ ↔ _
    cases localStep G p e.left <;> cases localStep H s e.right <;>
      first | exact ih _ _ | simp [Option.bind]

/-- Generated-language and marked-language characterizations for the same operational product. -/
theorem parallel_languages (G : Generator (A ⊕ C)) (H : Generator (B ⊕ C))
    (w : List (Event A B C)) :
    (w ∈ (parallel G H).L ↔ w.filterMap Event.left ∈ G.L ∧ w.filterMap Event.right ∈ H.L) ∧
    (w ∈ (parallel G H).Lm ↔ w.filterMap Event.left ∈ G.Lm ∧ w.filterMap Event.right ∈ H.Lm) := by
  constructor
  · simp only [Generator.L, Set.mem_ofPred_eq, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨q, r⟩, h⟩
      obtain ⟨hq, hr⟩ := (parallel_run_iff G H w q r).mp h
      exact ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
      exact ⟨(q, r), (parallel_run_iff G H w q r).mpr ⟨hq, hr⟩⟩
  · constructor
    · rintro ⟨⟨q, r⟩, h, hq, hr⟩
      obtain ⟨l, k⟩ := (parallel_run_iff G H w q r).mp h
      exact ⟨⟨q, l, hq⟩, ⟨r, k, hr⟩⟩
    · rintro ⟨⟨q, hq, mq⟩, ⟨r, hr, mr⟩⟩
      exact ⟨(q, r), (parallel_run_iff G H w q r).mpr ⟨hq, hr⟩, mq, mr⟩

/-- After a legal prefix, the next event fails exactly when a participant has no transition. -/
theorem first_failure_iff (G : Generator (A ⊕ C)) (H : Generator (B ⊕ C))
    (pre : List (Event A B C)) (e : Event A B C) (q : G.Q) (r : H.Q)
    (hpre : (parallel G H).run pre = some (q, r)) :
    (parallel G H).run (pre ++ [e]) = none ↔
      (∃ a, e.left = some a ∧ G.δ a q = none) ∨ (∃ b, e.right = some b ∧ H.δ b r = none) := by
  rw [run_append_event, hpre]
  cases e with
  | leftOnly a =>
    cases h : G.δ (.inl a) q <;> simp [parallel, localStep, Event.left, Event.right, h]
  | rightOnly b =>
    cases h : H.δ (.inl b) r <;> simp [parallel, localStep, Event.left, Event.right, h]
  | shared c =>
    cases hg : G.δ (.inr c) q <;> cases hh : H.δ (.inr c) r <;>
      simp [parallel, localStep, Event.left, Event.right, hg, hh]

end CassandrasLafortune


namespace ETFA2017

open RamadgeWonham.Shared IRQEvent

/-- An accepted joint step takes each participant's labeled edge. -/
theorem stepDiagrams_coordinate {e : IRQEvent} {ds : List IRQDiagram} {qs rs : List Nat}
    (h : stepDiagrams e ds qs = some rs) (i : Nat) {diagram : IRQDiagram}
    (hi : ds[i]? = some diagram) :
    ∃ q r, qs[i]? = some q ∧ rs[i]? = some r ∧ diagram.step e q = some r := by
  induction ds generalizing qs rs i with
  | nil => simp at hi
  | cons first rest ih =>
    cases qs with
    | nil => simp [stepDiagrams] at h
    | cons q tail =>
      cases hq : first.step e q with
      | none => simp [stepDiagrams, hq] at h
      | some r =>
        cases ht : stepDiagrams e rest tail with
        | none => simp [stepDiagrams, hq, ht] at h
        | some after =>
          simp [stepDiagrams, hq, ht] at h
          subst rs
          cases i with
          | zero =>
            simp at hi
            subst diagram
            exact ⟨q, r, rfl, rfl, hq⟩
          | succ j => exact ih ht j hi

private theorem cons_enabled (diagram : IRQDiagram) (q : Nat) (e : IRQEvent)
    (ds : List IRQDiagram) (qs : List Nat) :
    (stepDiagrams e (diagram :: ds) (q :: qs)).isSome = true ↔
      (diagram.step e q).isSome = true ∧ (stepDiagrams e ds qs).isSome = true := by
  cases hr : diagram.step e q <;> cases ht : stepDiagrams e ds qs <;>
    simp [stepDiagrams, hr, ht]

/-- Exact guards for delivering a pending request and entering its handler. Coordinates follow
Figures 3, 4, 8, 9, 10, 11(a–f,h). Delivery requires no pre-existing local or vector mask;
entry requires the vector's own hardware masking step, the ready state S2 of Figure 11(h),
an idle handler, and an inactive NMI. -/
theorem _root_.solution (hardware handler localMask vector gate pending lifecycle repeatIRQ
    vectorGate nmi context mask : Nat) :
    let q := [hardware, handler, localMask, vector, gate, pending, lifecycle, repeatIRQ,
              vectorGate, nmi, context, mask]
    ((componentStep hwDisable q).isSome = true ↔
      localMask = 0 ∧ gate = 0 ∧ pending = 2 ∧ lifecycle = 0 ∧ vectorGate = 0 ∧
      nmi = 0 ∧ context = 0) ∧
    ((componentStep irqEntry q).isSome = true ↔
      handler = 0 ∧ gate = 2 ∧ lifecycle = 2 ∧ nmi = 0 ∧ context = 1 ∧ mask = 2) := by
  dsimp only
  constructor
  · simp [componentStep, irqDiagrams, cons_enabled, IRQDiagram.step, IRQDiagram.edges,
      show stepDiagrams hwDisable [] [] = some [] from rfl]
  · simp [componentStep, irqDiagrams, cons_enabled, IRQDiagram.step, IRQDiagram.edges,
      show stepDiagrams irqEntry [] [] = some [] from rfl]

/-- Within an active NMI the IRQ model can observe a hardware request or NMI return. -/
theorem active_nmi_step {q r : List Nat} {e : IRQEvent} (inside : q[9]? = some 1)
    (taken : componentStep e q = some r) :
    (e = irq ∧ r[9]? = some 1) ∨ (e = nmiExit ∧ r[9]? = some 0) := by
  obtain ⟨p, s, hp, hs, hk⟩ :=
    stepDiagrams_coordinate taken 9 (show irqDiagrams[9]? = some .e from rfl)
  rw [inside] at hp
  cases hp
  cases e <;> simp_all [IRQDiagram.step, IRQDiagram.edges, List.lookup]

private theorem run_interval {stop : IRQEvent} {inState : List Nat → Prop}
    {allowed : IRQEvent → Prop}
    (closed : ∀ {q s e}, inState q → componentStep e q = some s → e ≠ stop →
      allowed e ∧ inState s)
    {q r : List Nat} {w : List IRQEvent} (initial : inState q)
    (running : irqComponents.runFrom q w = some r) (unfinished : stop ∉ w) :
    (∀ e ∈ w, allowed e) ∧ inState r := by
  induction w generalizing q with
  | nil =>
    change some q = some r at running
    cases running
    exact ⟨by simp, initial⟩
  | cons e w ih =>
    rw [CassandrasLafortune.runFrom_cons irqComponents q e w] at running
    change (componentStep e q).bind _ = _ at running
    cases hs : componentStep e q with
    | none =>
      rw [hs] at running
      change none = some r at running
      contradiction
    | some s =>
      rw [hs] at running
      change irqComponents.runFrom s w = some r at running
      have he : e ≠ stop := fun h ↦ unfinished (h ▸ List.mem_cons_self)
      have ht : stop ∉ w := fun h ↦ unfinished (List.mem_cons_of_mem _ h)
      obtain ⟨first, active⟩ := closed initial hs he
      obtain ⟨tail, final⟩ := ih active running ht
      exact ⟨fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ first) (tail a), final⟩

private theorem nmiEntry_active {q r : List Nat} (step : componentStep nmiEntry q = some r) :
    r[9]? = some 1 := by
  obtain ⟨s, t, _, hr, h⟩ :=
    stepDiagrams_coordinate step 9 (show irqDiagrams[9]? = some .e from rfl)
  simp [IRQDiagram.step, IRQDiagram.edges] at h
  exact h.2.symm ▸ hr

theorem hwDisable_reserves {q r : List Nat} (step : componentStep hwDisable q = some r) :
    irqReserved r := by
  obtain ⟨s, s', _, hs, h₁⟩ :=
    stepDiagrams_coordinate step 2 (show irqDiagrams[2]? = some .localMask from rfl)
  obtain ⟨t, t', _, ht, h₂⟩ :=
    stepDiagrams_coordinate step 6 (show irqDiagrams[6]? = some .b from rfl)
  simp [IRQDiagram.step, IRQDiagram.edges] at h₁ h₂
  exact ⟨h₁.2.symm ▸ hs, Or.inl (h₂.2.symm ▸ ht)⟩

/-- From hardware masking until this IRQ returns, another vector on this CPU cannot take
its hardware mask, which is observed here as `otherHwDisable`. -/
theorem reserved_step {q r : List Nat} {ev : IRQEvent} (busy : irqReserved q)
    (step : componentStep ev q = some r) (unfinished : ev ≠ irqExit) :
    ev ≠ otherHwDisable ∧ ev ≠ hwDisable ∧ ev ≠ localEnable ∧ irqReserved r := by
  obtain ⟨s, s', hq, hs, h₁⟩ :=
    stepDiagrams_coordinate step 2 (show irqDiagrams[2]? = some .localMask from rfl)
  obtain ⟨t, t', hp, ht, h₂⟩ :=
    stepDiagrams_coordinate step 6 (show irqDiagrams[6]? = some .b from rfl)
  obtain ⟨line, pre | pre⟩ := busy <;> rw [line] at hq <;> rw [pre] at hp <;>
    cases hq <;> cases hp <;> cases ev <;>
    simp [IRQDiagram.step, IRQDiagram.edges] at h₁ h₂ <;> simp_all [irqReserved]

/-- A hardware mask for this vector excludes every competing hardware mask and local
re-enable until its handler returns. Between NMI entry and exit only hardware IRQ arrivals
can occur in the IRQ projection. A complete legal trace exhibits NMI preemption of an IRQ. -/
theorem handler_preemption :
    (∀ (q s r : List Nat) (w : List IRQEvent), componentStep hwDisable q = some s →
      irqComponents.runFrom s w = some r → irqExit ∉ w →
      otherHwDisable ∉ w ∧ hwDisable ∉ w ∧ localEnable ∉ w) ∧
    (∀ (q s r : List Nat) (w : List IRQEvent), componentStep nmiEntry q = some s →
      irqComponents.runFrom s w = some r → nmiExit ∉ w → ∀ e ∈ w, e = irq) ∧
    irqComponents.run [irq, hwDisable, irqEntry, nmiEntry, nmiExit, irqExit, localEnable] =
      some initialComponents := by
  refine ⟨?_, ?_, rfl⟩
  · intro q s r w start running unfinished
    have closed {q r e} (h : irqReserved q) (t : componentStep e q = some r)
        (ne : e ≠ irqExit) :
        (e ≠ otherHwDisable ∧ e ≠ hwDisable ∧ e ≠ localEnable) ∧ irqReserved r := by
      obtain ⟨a, b, c, d⟩ := reserved_step h t ne
      exact ⟨⟨a, b, c⟩, d⟩
    obtain ⟨allEvents, _⟩ := run_interval closed (hwDisable_reserves start) running unfinished
    exact ⟨fun h ↦ (allEvents _ h).1 rfl, fun h ↦ (allEvents _ h).2.1 rfl,
      fun h ↦ (allEvents _ h).2.2 rfl⟩
  · intro q s r w start running unfinished
    have closed {q r : List Nat} {e} (h : q[9]? = some 1) (t : componentStep e q = some r)
        (ne : e ≠ nmiExit) : e = irq ∧ r[9]? = some 1 :=
      (active_nmi_step h t).resolve_right (fun v ↦ ne v.1)
    exact (run_interval closed (nmiEntry_active start) running unfinished).1

end ETFA2017
