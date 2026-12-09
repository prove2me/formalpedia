-- Prove2me | solution 1 for DynStrings.Supplement.native_run_conditional_exact
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-09T01:29:32.782941+00:00
-- url     : https://prove2.me/submissions/c4f8a18c-84c8-4cb7-9bb7-012feb3bfe7a

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM
import Theorems.hex_5c.hex_a4.Thm_DynStrings_Supplement_native_run_conditional_bound

open DynStrings.Supplement MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NativeRunExactProof

private structure DiscreteLaw {α : Type} (f : Coins → α) : Prop where
  countable : (Set.range f).Countable
  fibers : ∀ a, MeasurableSet {ω | f ω = a}

private theorem DiscreteLaw.of_measurable {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Coins → α} (hf : Measurable f) : DiscreteLaw f :=
  ⟨Set.to_countable _, fun a => (measurableSet_singleton a).preimage hf⟩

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
    cases P[c.pc]? with
    | none => simp only; exact DiscreteLaw.const _
    | some i =>
      cases i <;> simp only <;> try exact DiscreteLaw.const _
      case unif i j =>
        cases c.mem.regs j with
        | ptr b => simp only; exact DiscreteLaw.const _
        | word x =>
          simp only
          by_cases hx : x.toNat = 0
          · simp only [hx, if_true]
            exact DiscreteLaw.const _
          · simp only [hx, if_false]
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

theorem proveExact {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (before after : Program) (initial : Config w) (first second : ℕ)
    (event : Config w → Prop) (input : Config w → Config w) (test : Config w → Prop)
    (cursor : ∀ c, (input c).mem.coin = c.mem.coin) (p : ENNReal) (pBound : p ≤ 1)
    (uniform : ∀ c, event c → coinLaw {ω | test (run junk after ω (input c) second)} = p) :
    let prior (ω : Coins) := run junk before ω initial first
    let E := {ω | event (prior ω)}
    coinLaw (E ∩ {ω | test (run junk after ω (input (prior ω)) second)}) = coinLaw E * p := by
  classical
  intro prior E
  let _ : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance
  let follows (ω : Coins) := run junk after ω (input (prior ω)) second
  let B := {ω | test (follows ω)}
  have later (c : Config w) : MeasurableSet {ω | test (run junk after ω (input c) second)} := by
    have fibers := DiscreteLaw.fibers
      (DiscreteLaw.map (run_discrete junk after (input c) second) (fun x => decide (test x))) true
    simpa only [decide_eq_true_eq] using fibers
  have bare : DiscreteLaw follows :=
    DiscreteLaw.bind (run_discrete junk before initial first) (fun c => run_discrete junk after (input c) second)
  have Bmeas : MeasurableSet B := by
    have fibers := DiscreteLaw.fibers (DiscreteLaw.map bare (fun x => decide (test x))) true
    simpa only [B, decide_eq_true_eq] using fibers
  have upper : coinLaw (E ∩ B) ≤ coinLaw E * p :=
    native_run_conditional_bound junk before after initial first second event input test cursor p
      (fun c hc => (uniform c hc).le)
  have upperCompl : coinLaw (E ∩ Bᶜ) ≤ coinLaw E * (1 - p) :=
    native_run_conditional_bound junk before after initial first second event input (fun c => ¬ test c) cursor (1 - p) (by
      intro c hc
      change coinLaw ({ω | test (run junk after ω (input c) second)}ᶜ) ≤ 1 - p
      rw [prob_compl_eq_one_sub (later c), uniform c hc])
  have partition : coinLaw (E ∩ B) + coinLaw (E ∩ Bᶜ) = coinLaw E := by
    rw [← Set.sdiff_eq]
    exact measure_inter_add_sdiff E Bmeas
  have productSplit : coinLaw E * p + coinLaw E * (1 - p) = coinLaw E := by
    rw [← mul_add, add_comm p, tsub_add_cancel_of_le pBound, mul_one]
  have productFinite : coinLaw E * (1 - p) ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _)
    (ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top))
  change coinLaw (E ∩ B) = coinLaw E * p
  refine le_antisymm upper (ENNReal.le_of_add_le_add_right productFinite ?_)
  calc
    coinLaw E * p + coinLaw E * (1 - p) = coinLaw E := productSplit
    _ = coinLaw (E ∩ B) + coinLaw (E ∩ Bᶜ) := partition.symm
    _ ≤ coinLaw (E ∩ B) + coinLaw E * (1 - p) := add_le_add_right upperCompl _

end NativeRunExactProof

theorem solution {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (before after : Program) (initial : Config w) (first second : ℕ)
    (event : Config w → Prop) (input : Config w → Config w) (test : Config w → Prop)
    (cursor : ∀ c, (input c).mem.coin = c.mem.coin) (p : ENNReal) (pBound : p ≤ 1)
    (uniform : ∀ c, event c → coinLaw {ω | test (run junk after ω (input c) second)} = p) :
    let prior (ω : Coins) := run junk before ω initial first
    let E := {ω | event (prior ω)}
    coinLaw (E ∩ {ω | test (run junk after ω (input (prior ω)) second)}) = coinLaw E * p :=
  NativeRunExactProof.proveExact junk before after initial first second event input test cursor p pBound uniform
