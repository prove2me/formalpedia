-- Prove2me | solution 1 for ETFA2017.interrupt_trace_correct
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T01:26:43.318404+00:00
-- url     : https://prove2.me/submissions/9e985d57-be57-4e28-81c7-2d774bc7c751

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

open CassandrasLafortune RamadgeWonham.Shared

private theorem nmi_step (q : NMIPhase) (a : NMIEvent) :
    nmiComponents.δ a q.components = (nmiFigure.δ a q).map NMIPhase.components := by
  cases q <;> cases a <;> rfl

private theorem nmi_runFrom (q : NMIPhase) (w : List NMIEvent) :
    nmiComponents.runFrom q.components w =
      (nmiFigure.runFrom q w).map NMIPhase.components := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [runFrom_cons nmiComponents q.components a w, runFrom_cons nmiFigure q a w, nmi_step]
    cases h : nmiFigure.δ a q with
    | none => rfl
    | some r => exact ih r

/-- Executing the synchronized Figures 3, 4 and 6 gives exactly the labelled run of Figure 7. -/
theorem nmi_run (w : List NMIEvent) :
    nmiComponents.run w = (nmiFigure.run w).map NMIPhase.components :=
  nmi_runFrom .idle w

private theorem enabled_head {s q : NMIPhase} {a : NMIEvent} {w : List NMIEvent}
    (h : nmiFigure.runFrom s (a :: w) = some q) : nmiFigure.δ a s ≠ none := by
  intro hn
  rw [runFrom_cons nmiFigure s a w, hn] at h
  contradiction

private theorem nmi_shape (w : List NMIEvent) (q : NMIPhase)
    (h : nmiFigure.run w = some q) : ∃ n, w = nmiCycles n ++ q.fragment := by
  cases w with
  | nil =>
    have hq : NMIPhase.idle = q := Option.some.inj h
    subst q
    exact ⟨0, rfl⟩
  | cons a w =>
    have ha := enabled_head (s := .idle) h
    have : a = .request := by cases a <;> first | rfl | exact (ha rfl).elim
    subst a
    cases w with
    | nil =>
      have hq : NMIPhase.pending = q := Option.some.inj h
      subst q
      exact ⟨0, rfl⟩
    | cons b w =>
      have hb := enabled_head (s := .pending) (a := b) (w := w) h
      have : b = .entry := by cases b <;> first | rfl | exact (hb rfl).elim
      subst b
      cases w with
      | nil =>
        have hq : NMIPhase.handling = q := Option.some.inj h
        subst q
        exact ⟨0, rfl⟩
      | cons c w =>
        have hc := enabled_head (s := .handling) (a := c) (w := w) h
        have : c = .exit := by cases c <;> first | rfl | exact (hc rfl).elim
        subst c
        obtain ⟨n, hn⟩ := nmi_shape w q h
        exact ⟨n + 1, by simp [nmiCycles, hn]⟩

private theorem nmi_run_cycles (n : Nat) (q : NMIPhase) :
    nmiFigure.run (nmiCycles n ++ q.fragment) = some q := by
  induction n with
  | zero => cases q <;> rfl
  | succ n ih => exact ih

/-- The exact partial cycle at the end of a legal word determines its reached phase. -/
theorem nmi_phase_iff (w : List NMIEvent) (q : NMIPhase) :
    nmiFigure.run w = some q ↔ ∃ n, w = nmiCycles n ++ q.fragment := by
  constructor
  · exact nmi_shape w q
  · rintro ⟨n, rfl⟩
    exact nmi_run_cycles n q

/-- Figure 7 agrees with the component product on every run. The generated words end in
one of the three cycle fragments and the marked words end after exactly complete cycles. -/
private theorem nmi_fragments (w : List NMIEvent) :
    nmiComponents.run w = (nmiFigure.run w).map NMIPhase.components ∧
    (w ∈ nmiComponents.L ↔ ∃ n q, w = nmiCycles n ++ NMIPhase.fragment q) ∧
    (w ∈ nmiComponents.Lm ↔ ∃ n, w = nmiCycles n) := by
  refine ⟨nmi_run w, ?_, ?_⟩
  · change (nmiComponents.run w).isSome = true ↔ _
    rw [nmi_run]
    constructor
    · intro h
      cases hr : nmiFigure.run w with
      | none => rw [hr] at h; contradiction
      | some q =>
        obtain ⟨n, hn⟩ := (nmi_phase_iff w q).mp hr
        exact ⟨n, q, hn⟩
    · rintro ⟨n, q, rfl⟩
      simp [nmi_run_cycles]
  · change (∃ p, nmiComponents.run w = some p ∧ p ∈ nmiComponents.Qm) ↔ _
    rw [nmi_run]
    constructor
    · rintro ⟨p, hp, hm⟩
      cases hr : nmiFigure.run w with
      | none => rw [hr] at hp; contradiction
      | some q =>
        rw [hr] at hp
        have hqp : q.components = p := Option.some.inj hp
        subst p
        have hq : q = .idle := by cases q <;> first | rfl | exact (Bool.noConfusion hm.2)
        subst q
        simpa [NMIPhase.fragment] using (nmi_phase_iff w .idle).mp hr
    · rintro ⟨n, rfl⟩
      have hr := nmi_run_cycles n .idle
      rw [show NMIPhase.idle.fragment = [] from rfl, List.append_nil] at hr
      exact ⟨NMIPhase.idle.components, by rw [hr]; rfl, ⟨⟨trivial, rfl⟩, rfl⟩⟩

private theorem nmi_cycles_snoc (n : Nat) :
    nmiCycles (n + 1) = nmiCycles n ++ [.request, .entry, .exit] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun w ↦ .request :: .entry :: .exit :: w) ih

private theorem nmi_prefix_fragments (w : List NMIEvent) :
    (∃ k, List.IsPrefix w (nmiCycles k)) ↔ ∃ n q, w = nmiCycles n ++ NMIPhase.fragment q := by
  constructor
  · rintro ⟨k, rest, hw⟩
    have hk := nmi_run_cycles k .idle
    rw [show NMIPhase.idle.fragment = [] from rfl, List.append_nil, ← hw] at hk
    cases hr : nmiFigure.run w with
    | some q =>
      obtain ⟨n, h⟩ := (nmi_phase_iff w q).mp hr
      exact ⟨n, q, h⟩
    | none =>
      have absorb (s : List NMIEvent) :
          s.foldl (fun (o : Option NMIPhase) e ↦ o.bind (nmiFigure.δ e)) none = none := by
        induction s with
        | nil => rfl
        | cons _ _ ih => exact ih
      have concat : nmiFigure.run (w ++ rest) =
          rest.foldl (fun o e ↦ o.bind (nmiFigure.δ e)) (nmiFigure.run w) :=
        List.foldl_append
      rw [concat, hr] at hk
      have : (none : Option NMIPhase) = some .idle := (absorb rest).symm.trans hk
      contradiction
  · rintro ⟨n, q, rfl⟩
    refine ⟨n + 1, ?_⟩
    rw [nmi_cycles_snoc]
    cases q with
    | idle => exact ⟨[.request, .entry, .exit], by simp [NMIPhase.fragment]⟩
    | pending => exact ⟨[.entry, .exit], by simp [NMIPhase.fragment]⟩
    | handling => exact ⟨[.exit], by simp [NMIPhase.fragment]⟩

/-- The component product realizes Figure 7. Its generated language is the prefixes of
repeated request–entry–exit cycles. Its marked language is the complete cycles. -/
theorem nmi_lifecycle (w : List NMIEvent) :
    nmiComponents.run w = (nmiFigure.run w).map NMIPhase.components ∧
    (w ∈ nmiComponents.L ↔ ∃ n, List.IsPrefix w (nmiCycles n)) ∧
    (w ∈ nmiComponents.Lm ↔ ∃ n, w = nmiCycles n) := by
  obtain ⟨hr, hL, hm⟩ := nmi_fragments w
  exact ⟨hr, hL.trans (nmi_prefix_fragments w).symm, hm⟩

end ETFA2017


namespace ETFA2017

open RamadgeWonham.Shared

/-- State correspondence for the reachable product of the twelve component diagrams.
Several printed labels have the same component state. -/
def coordinates (q : Fin 38) : List Nat :=
  #[
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 2, 0, 0, 0, 1, 1, 2, 3],
    [0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 1, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 5],
    [0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 3],
    [0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 5],
    [0, 0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 7],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 3],
    [0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 5],
    [0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 0, 3],
    [0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0, 7],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 3],
    [0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 5],
    [0, 0, 1, 0, 2, 2, 0, 1, 0, 0, 2, 2],
    [0, 0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 7],
    [0, 0, 1, 0, 2, 2, 0, 1, 0, 1, 2, 2],
    [0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0, 7],
    [0, 0, 1, 1, 2, 2, 0, 1, 1, 0, 2, 4],
    [0, 0, 1, 1, 2, 2, 0, 1, 1, 1, 2, 4],
    [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 1, 0, 2, 0, 0, 0, 0, 1, 2, 0],
    [0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 1, 2],
    [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 6],
    [0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2],
    [0, 0, 1, 0, 2, 0, 2, 1, 0, 1, 1, 2],
    [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 6],
    [0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2],
    [0, 0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4],
    [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 6],
    [0, 0, 0, 1, 0, 2, 0, 1, 1, 1, 0, 4],
    [0, 0, 1, 1, 2, 0, 0, 0, 1, 0, 2, 3],
    [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 6]
  ][q.val]'q.isLt

/-- The state correspondence preserves every enabled successor and every missing edge. -/
theorem figureStep_coordinates (e : IRQEvent) (q : Fin 38) :
    (figureStep e q).map coordinates = componentStep e (coordinates q) := by
  cases e <;> revert q <;> decide

private theorem coordinate_marked (q : Fin 38) :
    componentMarked (coordinates q) = true ↔ q = 0 := by
  revert q
  decide

private theorem run_coordinates (w : List IRQEvent) (q : Fin 38) :
    irqComponents.runFrom (coordinates q) w = (irqFigure.runFrom q w).map coordinates := by
  induction w generalizing q with
  | nil => rfl
  | cons e es ih =>
    rw [CassandrasLafortune.runFrom_cons irqComponents (coordinates q) e es,
      CassandrasLafortune.runFrom_cons irqFigure q e es]
    change (componentStep e (coordinates q)).bind _ = ((figureStep e q).bind _).map _
    rw [← figureStep_coordinates]
    cases figureStep e q with
    | none => rfl
    | some r => exact ih r

private theorem endpoint_languages (o : Option (Fin 38)) :
    ((o.map coordinates).isSome = true ↔ o.isSome = true) ∧
    ((∃ q : List Nat, o.map coordinates = some q ∧ componentMarked q = true) ↔
      ∃ q : Fin 38, o = some q ∧ q = 0) := by
  cases o <;> simp [coordinate_marked]

/-- The component product and the independently transcribed Figure 11(g) have the same
generated and marked languages on every finite trace. -/
theorem irq_languages (w : List IRQEvent) :
    (w ∈ irqComponents.L ↔ w ∈ irqFigure.L) ∧ (w ∈ irqComponents.Lm ↔ w ∈ irqFigure.Lm) := by
  have run : irqComponents.run w = (irqFigure.run w).map coordinates :=
    run_coordinates w 0
  change ((irqComponents.run w).isSome = true ↔ (irqFigure.run w).isSome = true) ∧
    ((∃ q : List Nat, irqComponents.run w = some q ∧ componentMarked q = true) ↔
      ∃ q : Fin 38, irqFigure.run w = some q ∧ q = 0)
  rw [run]
  exact endpoint_languages (irqFigure.run w)

private def irqAlphabet : List IRQEvent :=
  [.irq, .irqEntry, .irqExit, .nmiEntry, .nmiExit, .disableIRQ, .enableIRQ, .localDisable,
   .localEnable, .hwDisable, .otherHwDisable]

private def reachableIn : Nat → List (Fin 38)
  | 0 => [0]
  | k + 1 =>
    let visited := reachableIn k
    (visited ++ visited.flatMap (fun q ↦ irqAlphabet.filterMap (fun e ↦ figureStep e q))).eraseDups

private theorem reachableIn_sound (k : Nat) (q : Fin 38) (h : q ∈ reachableIn k) :
    ∃ w, irqFigure.run w = some q := by
  induction k generalizing q with
  | zero =>
    have eq : q = 0 := List.mem_singleton.mp h
    exact ⟨[], eq ▸ rfl⟩
  | succ k ih =>
    obtain old | new := List.mem_append.mp (List.mem_eraseDups.mp h)
    · exact ih _ old
    · obtain ⟨p, visited, next⟩ := List.mem_flatMap.mp new
      obtain ⟨e, _, step⟩ := List.mem_filterMap.mp next
      obtain ⟨w, hw⟩ := ih _ visited
      refine ⟨w ++ [e], ?_⟩
      rw [CassandrasLafortune.run_append_event irqFigure, hw]
      exact step

/-- All 38 printed labels are reachable, and they represent exactly 30 distinct reachable
component tuples. The reachable-set computation stabilizes within seven steps. -/
theorem irq_state_counts : irqFigure.Accessible ∧
    ((List.finRange 38).map coordinates).eraseDups.length = 30 := by
  constructor
  · have covered : ∀ q : Fin 38, q ∈ reachableIn 7 := by decide
    exact fun q ↦ reachableIn_sound 7 q (covered q)
  · decide


end ETFA2017


namespace ETFA2017

open RamadgeWonham.Shared CassandrasLafortune

variable {ι E : Type} {A : ι → Type} [Fintype ι]
variable (G : (i : ι) → Generator (A i)) (view : (i : ι) → E → Option (A i))

private theorem routed_step_iff (q r : (i : ι) → (G i).Q) (e : E) :
    (routedSystem G view).δ e q = some r ↔
      ∀ i, localStep (G i) (q i) (view i e) = some (r i) := by
  unfold routedSystem
  dsimp only
  split
  next h =>
    constructor
    · rintro ⟨⟩ i
      exact (Option.some_get _).symm
    · intro eqs
      exact congrArg some (funext (fun i ↦ Option.get_of_eq_some (h i) (eqs i)))
  next h =>
    constructor
    · intro impossible
      cases impossible
    · intro eqs
      exact (h (fun i ↦ by simp [eqs i])).elim

private theorem local_cons {α : Type} (H : Generator α) (f : E → Option α)
    (q : H.Q) (e : E) (w : List E) :
    H.runFrom q ((e :: w).filterMap f) =
      (localStep H q (f e)).bind (fun u ↦ H.runFrom u (w.filterMap f)) := by
  cases hf : f e <;> simp [hf, localStep, runFrom_cons]

/-- The operational finite product reaches exactly the endpoints of all local projections. -/
theorem routed_runFrom_iff (w : List E) (q r : (i : ι) → (G i).Q) :
    (routedSystem G view).runFrom q w = some r ↔
      ∀ i, (G i).runFrom (q i) (w.filterMap (view i)) = some (r i) := by
  induction w generalizing q with
  | nil =>
    change some q = some r ↔ ∀ i, some (q i) = some (r i)
    simpa only [Option.some.injEq] using (funext_iff : q = r ↔ _)
  | cons e es ih =>
    rw [runFrom_cons (routedSystem G view) q e es]
    constructor
    · intro reached i
      obtain ⟨u, step, finish⟩ := Option.bind_eq_some_iff.mp reached
      rw [local_cons, (routed_step_iff G view q u e).mp step i]
      exact (ih u).mp finish i
    · intro each
      have steps (i : ι) := Option.bind_eq_some_iff.mp ((local_cons _ _ _ _ _).symm.trans (each i))
      choose u step finish using steps
      exact Option.bind_eq_some_iff.mpr ⟨u, (routed_step_iff G view q u e).mpr step, (ih u).mpr finish⟩

private theorem routed_blocked_iff (q : (i : ι) → (G i).Q) (e : E) :
    (routedSystem G view).δ e q = none ↔
      ∃ i a, view i e = some a ∧ (G i).δ a (q i) = none := by
  classical
  constructor
  · intro failed
    by_contra! available
    have hasNext (i : ι) : ∃ r, localStep (G i) (q i) (view i e) = some r := by
      cases h : view i e with
      | none => exact ⟨q i, by simp [localStep]⟩
      | some a =>
        cases h' : (G i).δ a (q i) with
        | none => exact (available i a h h').elim
        | some r => exact ⟨r, by simp [localStep, h']⟩
    choose r step using hasNext
    have := (routed_step_iff G view q r e).mpr step
    simp [failed] at this
  · rintro ⟨i, a, routed, failed⟩
    cases step : (routedSystem G view).δ e q with
    | none => rfl
    | some r =>
      have := (routed_step_iff G view q r e).mp step i
      simp [routed, localStep, failed] at this

variable {α : Type}

private theorem scan_ok (H : Generator α) (q r : H.Q) (k : Nat) (w : List α) :
    scanTrace H q k w = .ok r ↔ H.runFrom q w = some r := by
  induction w generalizing q k with
  | nil => simp [scanTrace, Generator.runFrom]
  | cons e es ih =>
    rw [runFrom_cons]
    cases h : H.δ e q with
    | none => simp [h, scanTrace]
    | some u => simpa [h, scanTrace] using ih u (k + 1)

private theorem scan_error (H : Generator α) (q : H.Q) (k : Nat) (pre : List α) (e : α)
    (post : List α) :
    scanTrace H q k (pre ++ e :: post) = .error (k + pre.length) ↔
      ∃ u, H.runFrom q pre = some u ∧ H.δ e u = none := by
  induction pre generalizing q k with
  | nil =>
    cases h : H.δ e q with
    | none => simp [scanTrace, Generator.runFrom, h]
    | some u =>
      have later (v : H.Q) (w : List α) (j : Nat) (hj : k < j) :
          scanTrace H v j w ≠ .error k := by
        induction w generalizing v j with
        | nil => simp [scanTrace]
        | cons x xs ih =>
          cases hx : H.δ x v with
          | none => simpa [scanTrace, hx] using Nat.ne_of_gt hj
          | some v' => simpa [scanTrace, hx] using ih v' (j + 1) (by omega)
      simpa [scanTrace, Generator.runFrom, h] using later u post (k + 1) (by omega)
  | cons x xs ih =>
    cases hx : H.δ x q with
    | none =>
      simp [scanTrace, runFrom_cons, hx]
    | some u =>
      simpa [scanTrace, runFrom_cons, hx, Nat.add_assoc, Nat.add_comm 1] using ih u (k + 1)

variable {cpus vectors : Nat} (N : Generator NMIEvent) (I : Generator IRQEvent)

/-- Section III. The checker succeeds precisely on the intersection of the projected languages. -/
theorem checkTrace_correct (w : List (SystemEvent cpus vectors)) :
    (∃ q, checkTrace N I w = .ok q) ↔
      ∀ s : Slot cpus vectors, w.filterMap (route s) ∈ (slotModel N I s).L := by
  let H := interruptSystem (cpus := cpus) (vectors := vectors) N I
  have endpoints (q : H.Q) :
      checkTrace N I w = .ok q ↔
      ∀ s : Slot cpus vectors, (slotModel N I s).run (w.filterMap (route s)) = some (q s) :=
    (scan_ok H H.q0 q 0 w).trans (routed_runFrom_iff (slotModel N I) route w H.q0 q)
  constructor
  · rintro ⟨q, ok⟩ s
    exact Option.isSome_iff_exists.mpr ⟨q s, (endpoints q).mp ok s⟩
  · intro legal
    choose q hq using (fun s ↦ Option.isSome_iff_exists.mp (legal s))
    exact ⟨q, (endpoints q).mpr hq⟩

/-- On first failure, every slot completed the prefix and some participant rejects the event. -/
theorem checkTrace_first_failure (pre : List (SystemEvent cpus vectors)) (e : SystemEvent cpus vectors)
    (post : List (SystemEvent cpus vectors)) :
    checkTrace N I (pre ++ e :: post) = .error pre.length ↔
      (∀ s : Slot cpus vectors, pre.filterMap (route s) ∈ (slotModel N I s).L) ∧
      ∃ (s : Slot cpus vectors) (a : s.Alphabet) (q : (slotModel N I s).Q), route s e = some a ∧
        (slotModel N I s).run (pre.filterMap (route s)) = some q ∧
        (slotModel N I s).δ a q = none := by
  let H := interruptSystem (cpus := cpus) (vectors := vectors) N I
  have err : checkTrace N I (pre ++ e :: post) = .error pre.length ↔
      ∃ q, H.runFrom H.q0 pre = some q ∧ H.δ e q = none := by
    change scanTrace H H.q0 0 (pre ++ e :: post) = .error pre.length ↔ _
    simpa only [Nat.zero_add] using scan_error H H.q0 0 pre e post
  rw [err]
  constructor
  · rintro ⟨q, reached, stuck⟩
    have each := (routed_runFrom_iff (slotModel N I) route pre H.q0 q).mp reached
    obtain ⟨s, a, hr, hd⟩ := (routed_blocked_iff (slotModel N I) route q e).mp stuck
    exact ⟨fun s ↦ Option.isSome_iff_exists.mpr ⟨q s, each s⟩, s, a, q s, hr, each s, hd⟩
  · rintro ⟨legal, s, a, u, hr, hu, hd⟩
    choose q hq using (fun i ↦ Option.isSome_iff_exists.mp (legal i))
    have eq : q s = u := Option.some.inj ((hq s).symm.trans hu)
    exact ⟨q, (routed_runFrom_iff (slotModel N I) route pre H.q0 q).mpr hq,
      (routed_blocked_iff (slotModel N I) route q e).mpr ⟨s, a, hr, eq ▸ hd⟩⟩

/-- Silent-step observational execution agrees with erasing hidden events from an actual run. -/
theorem observes_iff (H : Generator α) (visible : α → Bool) (q r : H.Q) (obs : List α) :
    Observes H visible q obs r ↔
      ∃ w, w.filter visible = obs ∧ H.runFrom q w = some r := by
  constructor
  · intro path
    induction path with
    | done q => exact ⟨[], rfl, rfl⟩
    | @silent q u r e obs step hidden _ ih =>
      obtain ⟨w, project, run⟩ := ih
      exact ⟨e :: w, by simp [hidden, project], by simp [runFrom_cons, step, run]⟩
    | @seen q u r e obs step shown _ ih =>
      obtain ⟨w, project, run⟩ := ih
      exact ⟨e :: w, by simp [shown, project], by simp [runFrom_cons, step, run]⟩
  · rintro ⟨w, rfl, run⟩
    induction w generalizing q with
    | nil =>
      change some q = some r at run
      cases run
      exact .done _
    | cons e w ih =>
      obtain ⟨u, step, suffix⟩ := Option.bind_eq_some_iff.mp ((runFrom_cons H q e w).symm.trans run)
      cases shown : visible e with
      | false => simpa [shown] using Observes.silent step shown (ih u suffix)
      | true => simpa [shown] using Observes.seen step shown (ih u suffix)

/-- Observed handler and mask events are compatible exactly when the checker accepts a
completion with hidden hardware requests. -/
theorem observedTrace_iff (obs : List (SystemEvent cpus vectors)) :
    (∃ q, Observes (interruptSystem N I) recorded (interruptSystem N I).q0 obs q) ↔
      ∃ w, w.filter recorded = obs ∧ ∃ q, checkTrace N I w = .ok q := by
  let H := interruptSystem (cpus := cpus) (vectors := vectors) N I
  constructor
  · rintro ⟨q, path⟩
    obtain ⟨w, proj, run⟩ := (observes_iff H recorded H.q0 q obs).mp path
    exact ⟨w, proj, q, (scan_ok H H.q0 q 0 w).mpr run⟩
  · rintro ⟨w, proj, q, ok⟩
    exact ⟨q, (observes_iff H recorded H.q0 q obs).mpr ⟨w, proj, (scan_ok H H.q0 q 0 w).mp ok⟩⟩

end ETFA2017


namespace ETFA2017

/-- The executable checker uses the modular products. A modeled trace passes exactly when
every CPU's NMI projection is legal in Figure 7 and every CPU/vector IRQ projection is
legal in the independently transcribed Figure 11(g). -/
theorem _root_.solution {cpus vectors : Nat} (w : List (SystemEvent cpus vectors)) :
    (∃ q, checkTrace nmiComponents irqComponents w = .ok q) ↔
      (∀ c, w.filterMap (nmiView c) ∈ nmiFigure.L) ∧
      (∀ c v, w.filterMap (irqView c v) ∈ irqFigure.L) := by
  rw [checkTrace_correct]
  have nmiLegal (u : List NMIEvent) : u ∈ nmiComponents.L ↔ u ∈ nmiFigure.L := by
    change (nmiComponents.run u).isSome = true ↔ (nmiFigure.run u).isSome = true
    rw [(nmi_lifecycle u).1]
    cases nmiFigure.run u <;> rfl
  constructor
  · intro each
    exact ⟨fun c ↦ (nmiLegal _).mp (each (c, none)),
      fun c v ↦ (irq_languages _).1.mp (each (c, some v))⟩
  · rintro ⟨nmi, irq⟩ ⟨c, _ | v⟩
    · exact (nmiLegal _).mpr (nmi c)
    · exact (irq_languages _).1.mpr (irq c v)

end ETFA2017
