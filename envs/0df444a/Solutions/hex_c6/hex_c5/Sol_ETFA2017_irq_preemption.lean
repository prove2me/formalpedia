-- Prove2me | solution 1 for ETFA2017.irq_preemption
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T01:26:30.261855+00:00
-- url     : https://prove2.me/submissions/4a71c359-03d8-4484-b457-bcacd6679c77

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

open RamadgeWonham.Shared

/-- For one vector, distinguish a CPU masked on its behalf from other local masks. -/
private inductive LocalMask where
  | clear | own | other
  deriving DecidableEq

private def localMaskOf (q : Fin 38) : LocalMask :=
  if (coordinates q)[2]? == some 0 then .clear
  else if (coordinates q)[4]? == some 2 then .own else .other

private def updateLocal (m : LocalMask) : Option IRQEvent → LocalMask
  | some .localEnable => .clear
  | some .hwDisable => .own
  | some .otherHwDisable | some .localDisable => .other
  | _ => m

private theorem mask_step (e : IRQEvent) (q : Fin 38) :
    (figureStep e q).map localMaskOf =
      (figureStep e q).map (fun _ ↦ updateLocal (localMaskOf q) (some e)) := by
  cases e <;> revert q <;> decide

/-- Who last masked a CPU since its most recent enable. -/
private inductive CPUMask (vectors : Nat) where
  | clear | software | vector (owner : Fin vectors)

private def forVector {v : Nat} (mask : CPUMask v) (i : Fin v) : LocalMask :=
  match mask with
  | .clear => .clear
  | .software => .other
  | .vector owner => if owner = i then .own else .other

private def updateCPU {c v : Nat} (cpu : Fin c) (mask : CPUMask v) :
    SystemEvent c v → CPUMask v
  | .hwDisable k i => if k = cpu then .vector i else mask
  | .localDisable k => if k = cpu then .software else mask
  | .localEnable k => if k = cpu then .clear else mask
  | _ => mask

private theorem mask_projection {c v : Nat} (cpu : Fin c) (i : Fin v) (mask : CPUMask v)
    (e : SystemEvent c v) :
    updateLocal (forVector mask i) (irqView cpu i e) = forVector (updateCPU cpu mask e) i := by
  cases e <;> simp only [irqView, updateCPU] <;>
    (try split_ifs) <;> simp_all [updateLocal, forVector]

private theorem projected_mask {c v : Nat} (cpu : Fin c) (i : Fin v) (w : List (SystemEvent c v))
    (p q : Fin 38) (mask : CPUMask v) (hp : localMaskOf p = forVector mask i)
    (h : irqFigure.runFrom p (w.filterMap (irqView cpu i)) = some q) :
    localMaskOf q = forVector (w.foldl (updateCPU cpu) mask) i := by
  induction w generalizing p mask with
  | nil =>
    change some p = some q at h
    cases h
    exact hp
  | cons e w ih =>
    have proj := mask_projection cpu i mask e
    cases he : irqView cpu i e with
    | none =>
      rw [List.filterMap_cons, he] at h
      exact ih p (updateCPU cpu mask e) (hp.trans (by simpa [he, updateLocal] using proj)) h
    | some a =>
      rw [List.filterMap_cons, he] at h
      change irqFigure.runFrom p (a :: w.filterMap (irqView cpu i)) = some q at h
      rw [CassandrasLafortune.runFrom_cons irqFigure p a] at h
      change (figureStep a p).bind _ = some q at h
      cases hs : figureStep a p with
      | none => rw [hs] at h; contradiction
      | some r =>
        have step := mask_step a p
        rw [hs] at step
        have hr : localMaskOf r = updateLocal (localMaskOf p) (some a) := Option.some.inj step
        apply ih r (updateCPU cpu mask e)
        · rw [hr, hp]
          simpa [he] using proj
        · rw [hs] at h
          exact h

private theorem active_owner (q : Fin 38) : inIRQHandler q = true → localMaskOf q = .own := by
  revert q
  decide

private theorem entry_owner (q : Fin 38) :
    (figureStep .irqEntry q).isSome = true → localMaskOf q = .own := by
  revert q
  decide

private theorem owner_unique {v : Nat} (m : CPUMask v) (i j : Fin v)
    (hi : forVector m i = .own) (hj : forVector m j = .own) : i = j := by
  cases m with
  | clear | software => contradiction
  | vector k =>
    simp only [forVector] at hi hj
    split_ifs at hi hj
    simp_all

/-- On a single CPU, while one IRQ handler is active, a distinct vector can neither
be in its handler nor enter it. The hardware request itself may still arrive. -/
theorem same_cpu_exclusion {cpus vectors : Nat} (w : List (SystemEvent cpus vectors))
    (cpu : Fin cpus) (i j : Fin vectors) (distinct : i ≠ j) (p q : Fin 38)
    (hi : irqFigure.run (w.filterMap (irqView cpu i)) = some p)
    (hj : irqFigure.run (w.filterMap (irqView cpu j)) = some q)
    (active : inIRQHandler p = true) :
    inIRQHandler q = false ∧ figureStep .irqEntry q = none := by
  have left := projected_mask cpu i w 0 p .clear rfl hi
  have right := projected_mask cpu j w 0 q .clear rfl hj
  have excluded : localMaskOf q ≠ .own := fun h ↦
    distinct (owner_unique _ i j (left.symm.trans (active_owner p active)) (right.symm.trans h))
  constructor
  · cases hv : inIRQHandler q with
    | false => rfl
    | true => exact (excluded (active_owner q hv)).elim
  · cases hs : figureStep .irqEntry q with
    | none => rfl
    | some q' => exact (excluded (entry_owner q (by rw [hs]; rfl))).elim

/-- An IRQ handler can be interrupted by a full NMI and then return. This witness runs
in the routed system, including the request that precedes NMI handler entry. -/
theorem nmi_preempts_irq :
    let w : List (SystemEvent 1 1) := [.irqRequest 0 0, .hwDisable 0 0, .irqEntry 0 0,
      .nmiRequest 0, .nmiEntry 0, .nmiExit 0, .irqExit 0 0]
    ((interruptSystem nmiFigure irqFigure).run w).isSome = true := by
  decide

/-- Distinct same-CPU IRQ handlers exclude each other. A modeled NMI can enter and
return inside a running IRQ handler, and a hardware IRQ can arrive during an NMI. -/
theorem _root_.solution :
    (∀ {cpus vectors : Nat} (w : List (SystemEvent cpus vectors)) (cpu : Fin cpus)
      (i j : Fin vectors) (p q : Fin 38), i ≠ j →
      irqFigure.run (w.filterMap (irqView cpu i)) = some p →
      irqFigure.run (w.filterMap (irqView cpu j)) = some q → inIRQHandler p = true →
      inIRQHandler q = false ∧ figureStep .irqEntry q = none) ∧
    (let w : List (SystemEvent 1 1) := [.irqRequest 0 0, .hwDisable 0 0, .irqEntry 0 0,
      .nmiRequest 0, .nmiEntry 0, .nmiExit 0, .irqExit 0 0]
     ((interruptSystem nmiFigure irqFigure).run w).isSome = true) ∧
    (figureStep .nmiEntry 7 = some 8 ∧ figureStep .irq 8 = some 18 ∧
      figureStep .irqEntry 8 = none ∧ figureStep .nmiExit 18 = some 14) := by
  exact ⟨fun w cpu i j p q h ↦ same_cpu_exclusion w cpu i j h p q,
    nmi_preempts_irq, by decide⟩

end ETFA2017
