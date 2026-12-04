-- Prove2me | solution 1 for DynStrings.Supplement.wordram_cost_measurable
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T20:34:49.269153+00:00
-- url     : https://prove2.me/submissions/c5c71e15-bfd4-4268-bb33-c62649983ce0

import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps

open MeasureTheory
namespace DynStrings.Supplement

set_option maxHeartbeats 1000000

private structure DiscreteLaw {α : Type} (f : Coins → α) : Prop where
  countable : (Set.range f).Countable
  fibers : ∀ a, MeasurableSet {ω | f ω = a}

private theorem DiscreteLaw.of_measurable {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Coins → α} (hf : Measurable f) : DiscreteLaw f :=
  ⟨Set.to_countable _, fun a => (measurableSet_singleton a).preimage hf⟩

private theorem DiscreteLaw.measurable {α : Type} [MeasurableSpace α] {f : Coins → α}
    (hf : DiscreteLaw f) : Measurable f := by
  intro S _
  have he : f ⁻¹' S = ⋃ a ∈ Set.range f, ⋃ _ : a ∈ S, {ω | f ω = a} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro h
      exact ⟨f ω, ⟨ω, rfl⟩, h, rfl⟩
    · rintro ⟨_, _, h, rfl⟩
      exact h
  rw [he]
  exact MeasurableSet.biUnion hf.countable fun a _ => MeasurableSet.iUnion fun _ => hf.fibers a

private theorem DiscreteLaw.const {α : Type} (a : α) : DiscreteLaw (fun _ => a) :=
  ⟨Set.countable_singleton a |>.mono (by simp), fun b => by
    by_cases h : a = b <;> simp [h]⟩

private theorem DiscreteLaw.bind {α β : Type} {f : Coins → α} {g : α → Coins → β}
    (hf : DiscreteLaw f) (hg : ∀ a, DiscreteLaw (g a)) : DiscreteLaw (fun ω => g (f ω) ω) := by
  constructor
  · refine (hf.countable.biUnion (fun a _ => (hg a).countable)).mono ?_
    rintro b ⟨ω, rfl⟩
    exact Set.mem_iUnion.mpr ⟨f ω, Set.mem_iUnion.mpr ⟨⟨ω, rfl⟩, ⟨ω, rfl⟩⟩⟩
  · intro b
    have he : {ω | g (f ω) ω = b} = ⋃ a ∈ Set.range f,
        {ω | f ω = a} ∩ {ω | g a ω = b} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range]
      constructor
      · intro h
        exact ⟨f ω, ⟨ω, rfl⟩, rfl, h⟩
      · rintro ⟨_, _, rfl, h⟩
        exact h
    rw [he]
    exact MeasurableSet.biUnion hf.countable fun a _ => (hf.fibers a).inter ((hg a).fibers b)

private theorem DiscreteLaw.map {α β : Type} {f : Coins → α} (hf : DiscreteLaw f) (g : α → β) :
    DiscreteLaw (fun ω => g (f ω)) :=
  hf.bind fun a => DiscreteLaw.const (g a)

private theorem DiscreteLaw.ite {α : Type} {p : Coins → Prop} [DecidablePred p]
    (hp : MeasurableSet {ω | p ω}) {f g : Coins → α} (hf : DiscreteLaw f) (hg : DiscreteLaw g) :
    DiscreteLaw (fun ω => if p ω then f ω else g ω) := by
  constructor
  · refine (hf.countable.union hg.countable).mono ?_
    rintro a ⟨ω, rfl⟩
    by_cases h : p ω
    · exact Or.inl ⟨ω, by simp [h]⟩
    · exact Or.inr ⟨ω, by simp [h]⟩
  · intro a
    have he : {ω | (if p ω then f ω else g ω) = a} =
        ({ω | p ω} ∩ {ω | f ω = a}) ∪ ({ω | p ω}ᶜ ∩ {ω | g ω = a}) := by
      ext ω
      by_cases h : p ω <;> simp [h]
    rw [he]
    exact (hp.inter (hf.fibers a)).union (hp.compl.inter (hg.fibers a))

private theorem draw_discrete (k r : ℕ) : DiscreteLaw (fun ω => draw (ω k) r) := by
  have h : Measurable (fun ω : Coins => ((ω k : unitInterval) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply k)
  apply DiscreteLaw.of_measurable
  unfold draw
  exact (h.mul_const (r : ℝ)).nat_floor.min measurable_const

private theorem step_discrete {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (P : Program) (c : Config w) : DiscreteLaw (fun ω => step junk P ω c) := by
  by_cases hs : c.status = .running
  · unfold step
    simp only [hs, ne_eq, not_true_eq_false, if_false]
    cases hi : P[c.pc]? with
    | none => simp only [hi]; exact DiscreteLaw.const _
    | some i =>
      cases i <;> simp only [hi] <;> try exact DiscreteLaw.const _
      case unif i j =>
        cases hj : c.mem.regs j with
        | ptr b => simp only [hj]; exact DiscreteLaw.const _
        | word x =>
          by_cases hx : x.toNat = 0
          · simp only [hj, hx, if_true]; exact DiscreteLaw.const _
          · simp only [hj, hx, if_false]
            exact (draw_discrete c.mem.coin x.toNat).map (β := Config w) fun d =>
              ⟨c.pc + 1, ⟨Function.update c.mem.regs i (.word (BitVec.ofNat w d)),
                c.mem.heap, c.mem.next, c.mem.coin + 1⟩, .running⟩
  · unfold step
    simp only [ne_eq, hs, not_false_eq_true, if_true]
    exact DiscreteLaw.const _

private theorem run_discrete {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (P : Program) (c : Config w) (n : ℕ) : DiscreteLaw (fun ω => run junk P ω c n) := by
  induction n with
  | zero => exact DiscreteLaw.const _
  | succ n ih =>
    simpa only [run, Function.iterate_succ_apply'] using ih.bind (step_discrete junk P)

private theorem halts_measurable {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (P : Program) (c : Config w) : MeasurableSet {ω | Halts junk P ω c} := by
  change MeasurableSet {ω | ∃ n, (run junk P ω c n).status = .halted}
  rw [show {ω | ∃ n, (run junk P ω c n).status = .halted} =
    ⋃ n, {ω | (run junk P ω c n).status = .halted} by ext ω; simp]
  exact MeasurableSet.iUnion fun n => ((run_discrete junk P c n).map Config.status).fibers _

private theorem haltTime_discrete {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (P : Program) (c : Config w) : DiscreteLaw (fun ω => haltTime junk P ω c) := by
  apply DiscreteLaw.of_measurable
  apply measurable_to_countable'
  intro n
  have hn : MeasurableSet {ω | (run junk P ω c n).status = .halted} :=
    ((run_discrete junk P c n).map Config.status).fibers _
  have he : {ω | haltTime junk P ω c = n} =
      ({ω | (run junk P ω c n).status = .halted} ∩
        ⋂ j : Fin n, {ω | (run junk P ω c j.1).status = .halted}ᶜ) ∪
      ({ω | ¬ Halts junk P ω c} ∩ {ω | (0 : ℕ) = n}) := by
    classical
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    by_cases h : Halts junk P ω c
    · rw [haltTime, dif_pos h]
      simp only [h, not_true_eq_false, false_and, or_false]
      change Nat.find (show ∃ k, (run junk P ω c k).status = .halted from h) = n ↔ _
      rw [Nat.find_eq_iff]
      exact and_congr_right fun _ => ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
    · have nh : (run junk P ω c n).status ≠ .halted := fun h' => h ⟨n, h'⟩
      simp [haltTime, h, nh]
  change MeasurableSet {ω | haltTime junk P ω c = n}
  rw [he]
  have hfinite : MeasurableSet (⋂ j : Fin n, {ω | (run junk P ω c j.1).status = .halted}ᶜ) :=
    MeasurableSet.iInter fun (j : Fin n) =>
      (((run_discrete junk P c j.1).map Config.status).fibers _).compl
  have hzero : MeasurableSet {ω : Coins | (0 : ℕ) = n} :=
    ((DiscreteLaw.const (0 : ℕ)).fibers n)
  exact (hn.inter hfinite).union ((halts_measurable junk P c).compl.inter hzero)

private theorem run_prefix_discrete {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (P : Program) (c : Config w) (ns : List ℕ) :
    DiscreteLaw (fun ω => ns.map (run junk P ω c)) := by
  induction ns with
  | nil => exact DiscreteLaw.const _
  | cons n ns ih => exact (run_discrete junk P c n).bind fun cn => ih.map (List.cons cn)

private theorem doOp_discrete {w : ℕ} (D : DataStructure) (junk : ℕ → ℕ → BitVec w)
    (st : HState w) (o : Op) : DiscreteLaw (fun ω => doOp D junk ω st o) := by
  classical
  let c : Config w := ⟨0, startMem D st o, .running⟩
  let P := D.prog o
  let result (T : ℕ) (fin : Mem w) (tr : ℕ) : Option (HState w × OpResult w) :=
    let outs := [fin.regs 0, fin.regs 1, fin.regs 2]
    some (⟨cleanup fin o.isGet, st.handles ++ [outs.take o.numOuts]⟩,
      ⟨outs, if o.isGet then pointee fin (fin.regs 0) else none, T, tr⟩)
  let cost (T : ℕ) (fin : Mem w) (ω : Coins) :=
    (Finset.range (T + 1)).sup fun k => transientAt st.mem.next fin (run junk P ω c k).mem
  have hcost (T : ℕ) (fin : Mem w) : DiscreteLaw (cost T fin) := by
    let ns := List.range (T + 1)
    let f := fun cfg : Config w => transientAt st.mem.next fin cfg.mem
    have h (ω : Coins) : cost T fin ω =
        (((ns.map (run junk P ω c)).map f).foldr max 0) := by
      rw [List.map_map]
      change _ = List.foldr (· ⊔ ·) (⊥ : ℕ) _
      rw [List.foldr_sup_eq_sup_toFinset]
      have himage (m : List ℕ) (g : ℕ → ℕ) :
          (m.map g).toFinset = m.toFinset.image g := by
        ext a
        simp
      rw [himage, Finset.sup_image]
      simp only [cost, ns, List.toFinset_range, f, Function.comp_def, id_eq]
    simpa only [← h] using (run_prefix_discrete junk P c ns).map (fun cs => (cs.map f).foldr max 0)
  let afterTime (T : ℕ) (ω : Coins) :=
    let fin := (run junk P ω c T).mem
    result T fin (cost T fin ω)
  have hT (T : ℕ) : DiscreteLaw (afterTime T) :=
    (run_discrete junk P c T).bind (g := fun final ω => result T final.mem (cost T final.mem ω))
      fun final => (hcost T final.mem).map (result T final.mem)
  exact DiscreteLaw.ite (halts_measurable junk P c)
    ((haltTime_discrete junk P c).bind hT) (DiscreteLaw.const none)

private theorem initState_discrete {w : ℕ} (D : DataStructure) (junk : ℕ → ℕ → BitVec w) :
    DiscreteLaw (fun ω => initState D junk ω) := by
  classical
  let c : Config w := ⟨0, ⟨fun _ => .word 0, fun _ => none, 0, 0⟩, .running⟩
  unfold initState
  apply DiscreteLaw.ite (halts_measurable junk D.init c) ?_ (DiscreteLaw.const none)
  exact (haltTime_discrete junk D.init c).bind fun n =>
    (run_discrete junk D.init c n).map (β := Option (HState w)) fun cf => some ⟨cf.mem, []⟩

private theorem stateBefore_discrete {w : ℕ} (D : DataStructure) (junk : ℕ → ℕ → BitVec w)
    (σ : List Op) (s : ℕ) : DiscreteLaw (fun ω => stateBefore D junk σ ω s) := by
  induction s with
  | zero => exact initState_discrete D junk
  | succ s ih =>
    refine ih.bind (g := fun st ω => st.bind (fun st => σ[s]?.bind fun o =>
      (doOp D junk ω st o).map Prod.fst)) ?_
    intro st
    cases st with
    | none => exact DiscreteLaw.const none
    | some st =>
      cases hs : σ[s]? with
      | none => simpa [hs] using (DiscreteLaw.const (none : Option (HState w)))
      | some o => simpa [hs] using (doOp_discrete D junk st o).map (Option.map Prod.fst)

private theorem opResult_discrete {w : ℕ} (D : DataStructure) (junk : ℕ → ℕ → BitVec w)
    (σ : List Op) (s : ℕ) : DiscreteLaw (fun ω => opResult D junk σ ω s) := by
  refine (stateBefore_discrete D junk σ s).bind
    (g := fun st ω => st.bind fun st => σ[s]?.bind fun o =>
      (doOp D junk ω st o).map Prod.snd) ?_
  intro st
  cases st with
  | none => exact DiscreteLaw.const none
  | some st =>
    cases hs : σ[s]? with
    | none => simpa [hs] using (DiscreteLaw.const (none : Option (OpResult w)))
    | some o => simpa [hs] using (doOp_discrete D junk st o).map (Option.map Prod.snd)

end DynStrings.Supplement

open DynStrings.Supplement

theorem solution :
    ∀ (w : ℕ) (D : DataStructure) (junk : ℕ → ℕ → BitVec w) (σ : List Op) (s : ℕ),
      Measurable (fun ω => resident D junk σ ω s) ∧
      Measurable (fun ω => opTime D junk σ ω s) ∧
      Measurable (fun ω => opTransient D junk σ ω s) := by
  intro w D junk σ s
  have ho := opResult_discrete D junk σ s
  exact ⟨((stateBefore_discrete D junk σ s).map fun st =>
      match st with | some st => (st.mem.space : ENNReal) | none => ⊤).measurable,
    (ho.map fun r => match r with | some r => (r.time : ENNReal) | none => ⊤).measurable,
    (ho.map fun r => match r with | some r => (r.transient : ENNReal) | none => ⊤).measurable⟩
