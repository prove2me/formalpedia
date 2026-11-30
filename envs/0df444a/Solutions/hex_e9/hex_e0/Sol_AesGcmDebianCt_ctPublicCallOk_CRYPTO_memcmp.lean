-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_CRYPTO_memcmp
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:09:57.788127+00:00
-- url     : https://prove2.me/submissions/d8e5c5e3-b07e-450f-94fd-4441b8a59b4b

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Mathlib.Tactic.IntervalCases
section
/-! # Two runs in lock step: the rules behind every constant-time proof of this mission

`Leakage.ObsEquiv prog arity stop₁ stop₂ s₁ s₂` says the runs from `s₁` and `s₂` reveal the same
observations and stop together. It is proved backwards, one step of both runs at a time:

* `oe_stop`: both runs have stopped;
* `oe_exec`: both runs fetch the same instruction at the same `pc`, it reveals the same values in
  both (`leakedValues`), and the successors are again observationally equivalent;
* `oe_hook`: both runs enter the same hooked function with the same revealed arguments, and the
  hook's results are observationally equivalent;
* `ct_of_rel`: a lemma of the shape "for every pair of related entry states and every continuation
  that is fine on related return states, the pair is fine" gives `ct_subroutine_ok`.

Stop conditions only need to agree on states with equal `pc`, `sp` and status (`StopCompat`);
`SubroutineStop a₁`, `SubroutineStop a₂` do when `a₁`, `a₂` agree on `lr` and `sp`
(`stopCompat_sub`). Loops are plain induction over the iteration index, and a call to a function of
the library is the callee's relational lemma applied with the caller's continuation. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Leakage

export AesGcmDebianCt (StopCompat)

/-! ## Determinism of a step -/

theorem externAt_none_of_fetch {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : p.fetchMem m pc = some i) : p.externAt? pc = none := by
  unfold Program.fetchMem at h
  cases hx : p.externAt? pc with
  | none => rfl
  | some f => simp [hx] at h

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

/-! ## The observation of one step -/

theorem hookName_none {p : Program} {pc : BitVec 64} (h : p.externAt? pc = none) :
    hookName? p pc = none := by
  unfold Program.externAt? Program.hookAtOff? at h
  rw [Option.or_eq_none_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.findSome?_eq_none_iff] at h1 h2
  unfold hookName?
  rw [Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
  constructor
  · rintro ⟨n, o⟩ hx
    have := h1 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all
  · rintro ⟨n, o⟩ hx
    have := h2 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all

theorem stepObs_exec {p : Program} {ar : String → Nat} {s : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) : stepObs p ar s = (s.pc, leakedValues i s) := by
  unfold stepObs
  rw [hookName_none (externAt_none_of_fetch hf), hf]

/-! ## Stop conditions -/

/-! ## Observational equivalence, backwards -/

section rules
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}


/-- One step of the simulation: the stops agree, the observations agree, and each step of the
first run is matched by a step of the second to states again included. -/
theorem obsIncluded_of_step {s₁ s₂ : State} (hstop : stop₁ s₁ ↔ stop₂ s₂)
    (hobs : stepObs p ar s₁ = stepObs p ar s₂)
    (hstep : ∀ s₁', Step p s₁ s₁' → ∃ s₂', Step p s₂ s₂' ∧ ObsIncluded p ar stop₁ stop₂ s₁' s₂') :
    ObsIncluded p ar stop₁ stop₂ s₁ s₂ := by
  intro t f₁ hr
  cases hr with
  | refl => exact ⟨s₂, ObsUntil.refl s₂, hstop⟩
  | @step _ s₁' _ t' hc hs hrest =>
    obtain ⟨s₂', hs₂, hinc⟩ := hstep s₁' hs
    obtain ⟨f₂, hr₂, hiff⟩ := hinc t' f₁ hrest
    refine ⟨f₂, ?_, hiff⟩
    rw [hobs]
    exact ObsUntil.step (fun h => hc (hstop.mpr h)) hs₂ hr₂

/-- Both runs execute instruction `i`, fetched at the same `pc`, revealing the same values. -/
theorem oe_exec (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {i : Instr}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (hf1 : p.fetchMem s₁.mem s₁.pc = some i) (hf2 : p.fetchMem s₂.mem s₂.pc = some i)
    (hl : leakedValues i s₁ = leakedValues i s₂)
    (h : ObsEquiv p ar stop₁ stop₂ (p.evalInst i s₁) (p.evalInst i s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := by
    rw [stepObs_exec hf1, stepObs_exec hf2, hpc, hl]
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_exec_eq hf1 hs]
    exact ⟨_, Step.exec hr2 hf2, h.1⟩
  · intro s₂' hs
    rw [step_exec_eq hf2 hs]
    exact ⟨_, Step.exec hr1 hf1, h.2⟩

theorem oe_congr {s₁ s₂ t₁ t₂ : State} (e1 : s₁ = t₁) (e2 : s₂ = t₂)
    (h : ObsEquiv p ar stop₁ stop₂ t₁ t₂) : ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  subst e1 e2; exact h

end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesGcmCtFw
end

section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64
end

section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

end Memory

namespace Heap

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64
end

section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

end Arm64
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmCtFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmCtFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmCtFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmCtLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmCtLib.program pl ex

theorem lib_text : opensslDebianAesGcmCtLib.text = opensslDebianAesGcmCtText := by
  unfold opensslDebianAesGcmCtLib; rfl

theorem text_code : opensslDebianAesGcmCtText.code = opensslDebianAesGcmCtPlacedCode := by
  unfold opensslDebianAesGcmCtText; rfl

theorem code_length : opensslDebianAesGcmCtPlacedCode.length = 67272 := by decide +kernel

theorem text_length : opensslDebianAesGcmCtLib.text.code.length = 67272 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmCtText.align = 32 := by unfold opensslDebianAesGcmCtText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (opensslDebianAesGcmCtLib.text.patched pl).length = 67272 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmCtLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmCtLib.Placeable pl := h.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    opensslDebianAesGcmCtText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat + 67272 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) : 67272 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmCtText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmCtText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 67272) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmCtLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 67272 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmCtLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmCtLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmCtText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 67272 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : opensslDebianAesGcmCtText.relocAt? off = none) :
    opensslDebianAesGcmCtText.patchedWord pl off = opensslDebianAesGcmCtText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmCtPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : opensslDebianAesGcmCtText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    opensslDebianAesGcmCtLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmCtFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

end AesGcmCtFw
end

section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AesGcmCtFw
end

section
/-! # Contracts, calls and hooks on two runs

The mission's judgment is `ctCallOk` / `ctPublicCallOk` (bundle `AesGcmDebianCt_Calls`).

**Proving one**: `publicCallOk_intro name off` / `callOk_intro` leave `CallCT` at the address
`pl.base + off`, with `EnvOk`; then `intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hpub hp₁ hp₂ hk`,
rewrite each state as `mkS …` (`mkS_self`) and step both runs (`rstep`, `rstepS`, `rstepC`,
`oe_chain`); at the return use `ret_of` and `hk`.

**Using one** (a call site): `call_of h name off` turns the callee's published theorem into `CallCT`
at its offset; `rstep` the `bl` (or `b`, a tail call) with `fetch_bl` / `fetch_b`, and apply the
`CallCT` with the caller's frames: its continuation receives `Ret` and the callee's post.

**`memcpy` / `memset`**: `oe_extern` runs both states through the hook, which reveals only its
three arguments. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj Leakage AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (MemcpyOk MemsetOk)

/-! ## Contracts -/

theorem symbol_mem {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    name ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst := by
  unfold lookup at h
  cases e : opensslDebianAesGcmCtText.symbols.find? (fun p => p.1 == name) with
  | none =>
    first
    | (simp [e] at h; done)
    | exact absurd h (by simp_all)
  | some p =>
    have h1 := List.mem_of_find?_eq_some e
    have h2 := List.find?_some e
    exact List.mem_map.mpr ⟨p, h1, by simpa using h2⟩

/-- To prove an internal contract: prove `CallCT` at the function's offset. -/
theorem callOk_intro {α : Type} {name : String} {n : Nat} {pre : Placement → α → State → SepProp}
    {Pub : α → α → Prop} {Post : Placement → CallPost α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctCallOk name n pre Pub Post := by
  refine ⟨symbol_mem hsym, fun pl ex hE => ?_⟩
  rw [show lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off from fnAddr_of hsym]
  exact h pl ex hE

/-- To prove an exported function's contract. -/
theorem publicCallOk_intro {α : Type} {name : String} {n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : Placement → CallPost α}
    (off : Nat) (hx : name ∈ lib.exports)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctPublicCallOk name n pre Pub Post :=
  ⟨hx, callOk_intro off hsym h⟩

/-- The states at a return of the call entered at `c`. -/
theorem ret_of {pl : Placement} {ex : String → Option (State → State)} {c f : State}
    (pc : f.pc = c.regs.regs 30#5) (sp : f.sp = c.sp) (run : f.status = .Running)
    (code : (lib.program pl ex).CodeLoaded f.mem)
    (kept : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f.regs.regs k = c.regs.regs k) :
    Ret pl ex c f := ⟨pc, sp, run, code, kept⟩

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-- Both runs execute instruction `i` at the same `pc`, revealing the same values. -/
theorem rstep (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {pc sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hf1 : (P pl ex).fetchMem m1 pc = some i) (hf2 : (P pl ex).fetchMem m2 pc = some i)
    (hl : leakedValues i (mkS s1 pc r1 sp ps1 m1 v1) = leakedValues i (mkS s2 pc r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s1 pc r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s2 pc r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ (mkS s1 pc r1 sp ps1 m1 v1) (mkS s2 pc r2 sp ps2 m2 v2) :=
  oe_exec (i := i) hc rfl rfl h1 h2 hf1 hf2 hl h

/-- `rstep` for an unrelocated instruction of a code slice. -/
theorem rstepS (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL1 : (P pl ex).CodeLoaded m1)
    (hCL2 : (P pl ex).CodeLoaded m2)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[k]? = some w) (hoff : off = F + 4 * k ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) :=
  rstep hc h1 h2 (fetch_slice hP hCL1 S k off hw hoff hr hd)
    (fetch_slice hP hCL2 S k off hw hoff hr hd) hl h

/-! ## Hooked external functions -/

end step

end AesGcmCtFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ AesGcmDebian.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

/-! ## Writing -/

end AesGcmCtFw
end

section
/-! `CRYPTO_memcmp`: text offsets `0x10570`–`0x105d4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_CRYPTO_memcmp : List (BitVec 32) := [0xd503245f#32, 0x4a030063#32, 0xb4000282#32, 0xf100405f#32, 0x54000181#32, 0xa9402408#32,
  0xa9402c2a#32, 0xca0a0108#32, 0xca0b0129#32, 0xaa090108#32, 0xd2800020#32, 0xf100011f#32,
  0x9a8003e0#32, 0xd65f03c0#32, 0xd503201f#32, 0xd503201f#32, 0x38401404#32, 0x38401425#32,
  0x4a050084#32, 0x2a040063#32, 0xf1000442#32, 0x54ffff61#32, 0x4b0303e0#32, 0x531f7c00#32,
  0xd65f03c0#32]

theorem s_CRYPTO_memcmp : Slice 0x10570 w_CRYPTO_memcmp := by unfold Slice w_CRYPTO_memcmp; decide +kernel

end AesGcmCtFw
end

section
/-! # `CRYPTO_memcmp` is constant-time at a call

Both runs follow the same path, chosen by the length `x2`: the empty case, the 16-byte case (two
`ldp`, then `csel`), or the byte loop. Addresses are `x0 + i` and `x1 + i`; every other register
and the flags set from secrets are never used in a branch or an address. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtMemcmp

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (bytesIn)

/-! ## The instructions of the function that the framework lacks -/

section ex
variable (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
  (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)

theorem x_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) :
    ∃ w, execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d w) sp ps m v := by
  refine ⟨(execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v)).regs.regs d, ?_⟩
  simp [execInstWithSvc, evalLogical, State.writeReg, hd]
  all_goals simp [mkS]

theorem x_orr32 (d n k : BitVec 5) (hd : d ≠ 31#5) :
    ∃ w, execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d w) sp ps m v := by
  refine ⟨(execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v)).regs.regs d, ?_⟩
  simp [execInstWithSvc, evalLogical, State.writeReg, hd]
  all_goals simp [mkS]

theorem x_eor64 (d n k : BitVec 5) (hd : d ≠ 31#5) :
    ∃ w, execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d w) sp ps m v := by
  refine ⟨(execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v)).regs.regs d, ?_⟩
  simp [execInstWithSvc, evalLogical, State.writeReg, hd]
  all_goals simp [mkS]

theorem x_orr64 (d n k : BitVec 5) (hd : d ≠ 31#5) :
    ∃ w, execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d w) sp ps m v := by
  refine ⟨(execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v)).regs.regs d, ?_⟩
  simp [execInstWithSvc, evalLogical, State.writeReg, hd]
  all_goals simp [mkS]

theorem x_csel (d n k : BitVec 5) (c : CondCode) (hd : d ≠ 31#5) :
    ∃ w, execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr k) c)
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d w) sp ps m v := by
  refine ⟨(execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr k) c)
      (mkS s0 pc r sp ps m v)).regs.regs d, ?_⟩
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.writeReg, hd, h]
  all_goals simp [mkS]

theorem x_neg32 (d k : BitVec 5) (hd : d ≠ 31#5) :
    ∃ w, execInstWithSvc svc (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d w) sp ps m v := by
  refine ⟨(execInstWithSvc svc (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr k) .LSL 0)
      (mkS s0 pc r sp ps m v)).regs.regs d, ?_⟩
  simp [execInstWithSvc, evalAddSub, State.writeReg, hd]
  all_goals simp [mkS]

theorem x_ubfm32 (d n : BitVec 5) (hd : d ≠ 31#5) (immr imms : Nat) :
    ∃ w, execInstWithSvc svc (.bitfield .W32 .UBFM (.gpr d) (.gpr n) immr imms)
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d w) sp ps m v := by
  refine ⟨(execInstWithSvc svc (.bitfield .W32 .UBFM (.gpr d) (.gpr n) immr imms)
      (mkS s0 pc r sp ps m v)).regs.regs d, ?_⟩
  simp [execInstWithSvc, execBitfield, State.writeReg, hd]
  all_goals simp [mkS]

theorem x_ldrb_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n) 1 = true) :
    ∃ w, execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) off))
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t w) sp ps m v := by
  refine ⟨(execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) off))
      (mkS s0 pc r sp ps m v)).regs.regs t, ?_⟩
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]
  all_goals simp [mkS]

theorem x_subs (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

end ex

/-! ## The two runs -/

/-- The registers a return keeps: `x30` and `x19`–`x29` are those of the call. -/
def Keeps (c : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → r k = c.regs.regs k

theorem keeps_upd {c : State} {r : BitVec 5 → BitVec 64} (h : Keeps c r) (d : BitVec 5)
    (w : BitVec 64) (hd : d.toNat < 19) : Keeps c (upd r d w) := by
  intro k hk
  rw [upd_apply, if_neg (fun e => by subst e; omega)]
  exact h k hk

section runs
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}
  (hc : StopCompat stop₁ stop₂) (hP : opensslDebianAesGcmCtLib.Placeable pl)
  {c1 c2 : State} {sp a b : BitVec 64} {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}
  (run1 : c1.status = .Running) (run2 : c2.status = .Running)
  (hC1 : (P pl ex).CodeLoaded m1) (hC2 : (P pl ex).CodeLoaded m2)
  (lr : c1.regs.regs 30#5 = c2.regs.regs 30#5)
  (done : ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState), Keeps c1 r1 → Keeps c2 r2 →
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS c1 (c1.regs.regs 30#5) r1 sp ps1 m1 v1)
      (mkS c2 (c2.regs.regs 30#5) r2 sp ps2 m2 v2))

include hc hP run1 run2 hC1 hC2 done

/-- A `ret` reached with the call's `x30`. -/
theorem retStep (k off : Nat) (hw : w_CRYPTO_memcmp[k]? = some 0xd65f03c0#32)
    (hoff : off = 0x10570 + 4 * k ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (k1 : Keeps c1 r1) (k2 : Keeps c2 r2) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS c1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS c2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp k off _ (.ret (.gpr 30#5)) hw hoff hr
    (by rfl) rfl ?_
  rw [ex_ret, ex_ret, k1 30#5 (by decide), k2 30#5 (by decide)]
  exact done r1 r2 ps1 ps2 k1 k2

/-- `neg w0, w3; lsr w0, w0, #31; ret`. -/
theorem tail (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (k1 : Keeps c1 r1)
    (k2 : Keeps c2 r2) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS c1 (pl.base + BitVec.ofNat 64 0x105c8) r1 sp ps1 m1 v1)
      (mkS c2 (pl.base + BitVec.ofNat 64 0x105c8) r2 sp ps2 m2 v2) := by
    -- neg w0, w3
    refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 22 0x105c8 0x4b0303e0#32
      (.addSubShift .W32 .SUB (.gpr 0#5) .xzr (.gpr 3#5) .LSL 0) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    obtain ⟨w9, e9⟩ := x_neg32 (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x105c8) _
      sp ps1 m1 v1 0#5 3#5 (by decide)
    rw [e9]
    obtain ⟨w10, e10⟩ := x_neg32 (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x105c8) _
      sp ps2 m2 v2 0#5 3#5 (by decide)
    rw [e10, pc4]
    -- lsr w0, w0, #31
    refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 23 0x105cc 0x531f7c00#32
      (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 0#5) 31 31) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    obtain ⟨w11, e11⟩ := x_ubfm32 (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x105cc) _
      sp ps1 m1 v1 0#5 0#5 (by decide) 31 31
    rw [e11]
    obtain ⟨w12, e12⟩ := x_ubfm32 (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x105cc) _
      sp ps2 m2 v2 0#5 0#5 (by decide) 31 31
    rw [e12, pc4]
    refine retStep hc hP run1 run2 hC1 hC2 done 24 0x105d0 (by rfl) (by decide)
      (by decide +kernel) _ _ _ _ ?_ ?_
    all_goals repeat' (first | assumption | refine keeps_upd ?_ _ _ (by decide))

/-- The byte loop with `n` bytes left, then the result and the return. -/
theorem loop (L : Nat) (hL : L < 2 ^ 64)
    (R1 : ∀ i < L, m1.canRead (a + BitVec.ofNat 64 i) 1 = true)
    (R2 : ∀ i < L, m2.canRead (a + BitVec.ofNat 64 i) 1 = true)
    (S1 : ∀ i < L, m1.canRead (b + BitVec.ofNat 64 i) 1 = true)
    (S2 : ∀ i < L, m2.canRead (b + BitVec.ofNat 64 i) 1 = true) :
    ∀ n, 1 ≤ n → ∀ k, k + n = L → ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState),
      r1 0#5 = a + BitVec.ofNat 64 k → r2 0#5 = a + BitVec.ofNat 64 k →
      r1 1#5 = b + BitVec.ofNat 64 k → r2 1#5 = b + BitVec.ofNat 64 k →
      r1 2#5 = BitVec.ofNat 64 n → r2 2#5 = BitVec.ofNat 64 n → Keeps c1 r1 → Keeps c2 r2 →
      ObsEquiv (P pl ex) arity stop₁ stop₂
        (mkS c1 (pl.base + BitVec.ofNat 64 0x105b0) r1 sp ps1 m1 v1)
        (mkS c2 (pl.base + BitVec.ofNat 64 0x105b0) r2 sp ps2 m2 v2) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _ k hk r1 r2 ps1 ps2 a1 a2 b1 b2 n1 n2 k1 k2
    -- ldrb w4, [x0], #1
    refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 16 0x105b0 0x38401404#32
      (.ldr .W32 .B8 false (.gpr 4#5) (.PostIndex (.gpr 0#5) 1#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl)
      (by simp [leakedValues, evalAddrMode, mkS_readGpr, a1, a2]) ?_
    obtain ⟨w1, e1⟩ := x_ldrb_post (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x105b0) r1
      sp ps1 m1 v1 4#5 0#5 (by decide) (by decide) 1#64 (a1 ▸ R1 k (by omega))
    obtain ⟨w2, e2⟩ := x_ldrb_post (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x105b0) r2
      sp ps2 m2 v2 4#5 0#5 (by decide) (by decide) 1#64 (a2 ▸ R2 k (by omega))
    rw [e1, e2, pc4]
    -- ldrb w5, [x1], #1
    refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 17 0x105b4 0x38401425#32
      (.ldr .W32 .B8 false (.gpr 5#5) (.PostIndex (.gpr 1#5) 1#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl)
      (by simp [leakedValues, evalAddrMode, mkS_readGpr, b1, b2]) ?_
    obtain ⟨w3, e3⟩ := x_ldrb_post (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x105b4)
      (upd (upd r1 0#5 (r1 0#5 + 1#64)) 4#5 w1)
      sp ps1 m1 v1 5#5 1#5 (by decide) (by decide) 1#64 (by simpa [b1] using S1 k (by omega))
    obtain ⟨w4, e4⟩ := x_ldrb_post (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x105b4)
      (upd (upd r2 0#5 (r2 0#5 + 1#64)) 4#5 w2)
      sp ps2 m2 v2 5#5 1#5 (by decide) (by decide) 1#64 (by simpa [b2] using S2 k (by omega))
    rw [e3, e4, pc4]
    -- eor w4, w4, w5
    refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 18 0x105b8 0x4a050084#32
      (.logicalShift .W32 .EOR (.gpr 4#5) (.gpr 4#5) (.gpr 5#5) .LSL 0) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    obtain ⟨w5, e5⟩ := x_eor32 (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x105b8) _
      sp ps1 m1 v1 4#5 4#5 5#5 (by decide)
    rw [e5]
    obtain ⟨w6, e6⟩ := x_eor32 (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x105b8) _
      sp ps2 m2 v2 4#5 4#5 5#5 (by decide)
    rw [e6, pc4]
    -- orr w3, w3, w4
    refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 19 0x105bc 0x2a040063#32
      (.logicalShift .W32 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    obtain ⟨w7, e7⟩ := x_orr32 (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x105bc) _
      sp ps1 m1 v1 3#5 3#5 4#5 (by decide)
    rw [e7]
    obtain ⟨w8, e8⟩ := x_orr32 (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x105bc) _
      sp ps2 m2 v2 3#5 3#5 4#5 (by decide)
    rw [e8, pc4]
    -- subs x2, x2, #1
    refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 20 0x105c0 0xf1000442#32
      (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 1#12 false) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [x_subs _ _ _ _ _ _ _ _ 2#5 2#5 (by decide) (by decide),
      x_subs _ _ _ _ _ _ _ _ 2#5 2#5 (by decide) (by decide), pc4,
      show BitVec.zeroExtend 64 (1#12) = 1#64 from rfl]
    simp only [upd_apply, BitVec.reduceEq, if_false, a1, a2, b1, b2, n1, n2]
    -- b.ne
    refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 21 0x105c4 0x54ffff61#32
      (.bCond .NE 0xffffffffffffffec#64) (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
    rw [ex_bcond, ex_bcond, ne_cmp]
    have hsub : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    have hne : (BitVec.ofNat 64 (n + 1) ≠ 1#64) ↔ n ≠ 0 := by
      rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp
    rw [hsub]
    simp only [hne]
    by_cases h0 : n = 0
    · subst h0
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, pc4]
      exact tail hc hP run1 run2 hC1 hC2 done _ _ _ _ (by repeat' (first | assumption | refine keeps_upd ?_ _ _ (by decide)))
        (by repeat' (first | assumption | refine keeps_upd ?_ _ _ (by decide)))
    · simp only [ne_eq, h0, not_false_eq_true, decide_true, if_true]
      rw [show pl.base + BitVec.ofNat 64 0x105c4 + 0xffffffffffffffec#64 =
        pl.base + BitVec.ofNat 64 0x105b0 by rw [BitVec.add_assoc]; rfl]
      refine ih (by omega) (k + 1) (by omega) _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [a1, BitVec.ofNat_add, BitVec.add_assoc]
      · simp [a2, BitVec.ofNat_add, BitVec.add_assoc]
      · simp [b1, BitVec.ofNat_add, BitVec.add_assoc]
      · simp [b2, BitVec.ofNat_add, BitVec.add_assoc]
      · simp
      · simp
      all_goals repeat' (first | assumption | refine keeps_upd ?_ _ _ (by decide))

end runs

set_option maxHeartbeats 2000000 in
/-- The statement. -/
theorem memcmp_ct : ctPublicCallOk "CRYPTO_memcmp" 3 memcmpPre memcmpPub memcmpPost := by
  refine publicCallOk_intro 0x10570 (by decide +kernel) (by decide +kernel) (fun pl ex hE => ?_)
  intro stop₁ stop₂ hc c1 c2 x1 x2 F1 F2 he ha hpub hp1 hp2 hk
  have hP := placeable hE
  obtain ⟨roA, roB, x, y⟩ := x1
  obtain ⟨roA', roB', x', y'⟩ := x2
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (ha 0#5 (by decide)).symm
  have a1 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (ha 1#5 (by decide)).symm
  have a2 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (ha 2#5 (by decide)).symm
  -- the memory
  have M1 := hp1
  have M2 := hp2
  simp only [memcmpPre] at M1 M2
  rw [sepConj_assoc, sat_pure_sep] at M1 M2
  obtain ⟨⟨hx1, hy1⟩, M1⟩ := M1
  obtain ⟨⟨hx2, hy2⟩, M2⟩ := M2
  have r64 : ∀ (c : State) (k : BitVec 5), k ≠ 31#5 → c.readReg64 (.gpr k) = c.regs.regs k :=
    fun c k h => readGpr_eq c k h
  have x0r : ∀ c : State, c.readReg64 .x0 = c.regs.regs 0#5 := fun c => r64 c 0#5 (by decide)
  have x1r : ∀ c : State, c.readReg64 .x1 = c.regs.regs 1#5 := fun c => r64 c 1#5 (by decide)
  have x2r : ∀ c : State, c.readReg64 .x2 = c.regs.regs 2#5 := fun c => r64 c 2#5 (by decide)
  rw [x2r] at hx1 hx2
  rw [a2] at hx2
  set a := c1.regs.regs 0#5 with ha0
  set b := c1.regs.regs 1#5 with hb0
  set L := (c1.regs.regs 2#5).toNat with hL0
  have hL : L < 2 ^ 64 := (c1.regs.regs 2#5).isLt
  have hn2 : c1.regs.regs 2#5 = BitVec.ofNat 64 L := by rw [hL0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have Ax1 : Readable c1.mem a x := by
    refine readable_of_bytesIn (ro := roA)
      (F := bytesIn roB (c1.readReg64 .x1) y ∗ lib.dataInit pl ∗ F1) ?_
    rw [← show c1.readReg64 .x0 = a from x0r c1]
    exact Satisfies.of_eq M1 (by ac_rfl)
  have By1 : Readable c1.mem b y := by
    refine readable_of_bytesIn (ro := roB)
      (F := bytesIn roA (c1.readReg64 .x0) x ∗ lib.dataInit pl ∗ F1) ?_
    rw [← show c1.readReg64 .x1 = b from x1r c1]
    exact Satisfies.of_eq M1 (by ac_rfl)
  have Ax2 : Readable c2.mem a x' := by
    refine readable_of_bytesIn (ro := roA')
      (F := bytesIn roB' (c2.readReg64 .x1) y' ∗ lib.dataInit pl ∗ F2) ?_
    rw [← show c2.readReg64 .x0 = a from (x0r c2).trans a0]
    exact Satisfies.of_eq M2 (by ac_rfl)
  have By2 : Readable c2.mem b y' := by
    refine readable_of_bytesIn (ro := roB')
      (F := bytesIn roA' (c2.readReg64 .x0) x' ∗ lib.dataInit pl ∗ F2) ?_
    rw [← show c2.readReg64 .x1 = b from (x1r c2).trans a1]
    exact Satisfies.of_eq M2 (by ac_rfl)
  have R1 : ∀ o n, o + n ≤ L → c1.mem.canRead (a + BitVec.ofNat 64 o) n = true :=
    fun o n h => canRead_slice Ax1 o n (by omega)
  have R2 : ∀ o n, o + n ≤ L → c2.mem.canRead (a + BitVec.ofNat 64 o) n = true :=
    fun o n h => canRead_slice Ax2 o n (by omega)
  have S1 : ∀ o n, o + n ≤ L → c1.mem.canRead (b + BitVec.ofNat 64 o) n = true :=
    fun o n h => canRead_slice By1 o n (by omega)
  have S2 : ∀ o n, o + n ≤ L → c2.mem.canRead (b + BitVec.ofNat 64 o) n = true :=
    fun o n h => canRead_slice By2 o n (by omega)
  -- the return
  have done : ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState), Keeps c1 r1 → Keeps c2 r2 →
      ObsEquiv (P pl ex) arity stop₁ stop₂
        (mkS c1 (c1.regs.regs 30#5) r1 c1.sp ps1 c1.mem c1.vregs.regs)
        (mkS c2 (c2.regs.regs 30#5) r2 c1.sp ps2 c2.mem c2.vregs.regs) := by
    intro r1 r2 ps1 ps2 k1 k2
    refine hk _ _ ?_ ?_ ⟨?_, ?_⟩
    · exact ret_of rfl rfl he.run₁ he.code₁ (fun k h _ => k1 k h)
    · exact ret_of rfl he.sp he.run₂ he.code₂ (fun k h _ => k2 k h)
    · exact M1
    · exact M2
  -- the entry
  have e1 : c1 = mkS c1 (pl.base + BitVec.ofNat 64 0x10570) c1.regs.regs c1.sp c1.pstate c1.mem
      c1.vregs.regs := by rw [← he.pc₁]; exact (mkS_self c1).symm
  have e2 : c2 = mkS c2 (pl.base + BitVec.ofNat 64 0x10570) c2.regs.regs c1.sp c2.pstate c2.mem
      c2.vregs.regs := by rw [← he.pc₂, he.sp]; exact (mkS_self c2).symm
  refine oe_congr e1 e2 ?_
  have run1 := he.run₁
  have run2 := he.run₂
  have hC1 := he.code₁
  have hC2 := he.code₂
  have K1 : Keeps c1 c1.regs.regs := fun _ _ => rfl
  have K2 : Keeps c2 c2.regs.regs := fun _ _ => rfl
  generalize hr1 : c1.regs.regs = r1 at K1 ⊢
  generalize hr2 : c2.regs.regs = r2 at K2 ⊢
  have q10 : r1 0#5 = a := by rw [ha0, hr1]
  have q11 : r1 1#5 = b := by rw [hb0, hr1]
  have q12 : r1 2#5 = BitVec.ofNat 64 L := by rw [← hr1]; exact hn2
  have q20 : r2 0#5 = a := by rw [← hr2]; exact a0
  have q21 : r2 1#5 = b := by rw [← hr2]; exact a1
  have q22 : r2 2#5 = BitVec.ofNat 64 L := by rw [← hr2, a2]; exact hn2
  clear_value a b L
  -- bti
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 0 0x10570 0xd503245f#32 (.hint 0x22#7)
    (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_hint, ex_hint, pc4]
  -- eor w3, w3, w3
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 1 0x10574 0x4a030063#32
    (.logicalShift .W32 .EOR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  obtain ⟨w1, f1⟩ := x_eor32 (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x10574) r1
    c1.sp c1.pstate c1.mem c1.vregs.regs 3#5 3#5 3#5 (by decide)
  obtain ⟨w2, f2⟩ := x_eor32 (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x10574) r2
    c1.sp c2.pstate c2.mem c2.vregs.regs 3#5 3#5 3#5 (by decide)
  rw [f1, f2, pc4]
  -- cbz x2
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 2 0x10578 0xb4000282#32
    (.cbz .W64 false (.gpr 2#5) 0x50#64) (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_cbz 2#5 (by decide), ex_cbz 2#5 (by decide)]
  simp only [upd_apply, BitVec.reduceEq, if_false, q12, q22]
  have K1' := keeps_upd K1 3#5 w1 (by decide)
  have K2' := keeps_upd K2 3#5 w2 (by decide)
  by_cases h0 : BitVec.ofNat 64 L = 0#64
  · simp only [h0, if_true]
    rw [show pl.base + BitVec.ofNat 64 0x10578 + 0x50#64 = pl.base + BitVec.ofNat 64 0x105c8 by
      rw [BitVec.add_assoc]; rfl]
    exact tail hc hP run1 run2 hC1 hC2 done _ _ _ _ K1' K2'
  simp only [h0, if_false, pc4]
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exact absurd (by rw [h]) h0
    · exact h
  -- cmp x2, #16
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 3 0x1057c 0xf100405f#32
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 16#12 false) (by rfl) (by decide) (by decide +kernel)
    (by rfl) rfl ?_
  rw [ex_cmp_imm 2#5 (by decide), ex_cmp_imm 2#5 (by decide), pc4,
    show BitVec.zeroExtend 64 (16#12) = 16#64 from rfl]
  simp only [upd_apply, BitVec.reduceEq, if_false, q12, q22]
  -- b.ne
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 4 0x10580 0x54000181#32
    (.bCond .NE 0x30#64) (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_bcond, ex_bcond, ne_cmp]
  by_cases h16 : BitVec.ofNat 64 L = 16#64
  swap
  · simp only [ne_eq, h16, not_false_eq_true, decide_true, if_true]
    rw [show pl.base + BitVec.ofNat 64 0x10580 + 0x30#64 = pl.base + BitVec.ofNat 64 0x105b0 by
      rw [BitVec.add_assoc]; rfl]
    refine loop hc hP run1 run2 hC1 hC2 done L hL (fun i h => R1 i 1 (by omega))
      (fun i h => R2 i 1 (by omega)) (fun i h => S1 i 1 (by omega)) (fun i h => S2 i 1 (by omega))
      L hL1 0 (by omega) _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ K1' K2'
    all_goals simp [q10, q11, q12, q20, q21, q22]
  have hLe : L = 16 := by
    have := congrArg BitVec.toNat h16
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at this
  simp only [ne_eq, h16, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, pc4]
  -- ldp x8, x9, [x0]
  have z : ∀ y : BitVec 64, y + 0#64 = y + BitVec.ofNat 64 0 := fun _ => rfl
  have z8 : ∀ y : BitVec 64, y + 0#64 + 8#64 = y + BitVec.ofNat 64 8 := fun y => by
    rw [BitVec.add_zero]
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 5 0x10584 0xa9402408#32
    (.ldp .W64 false (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 0#5) 0#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) (by simp [leakedValues, evalAddrMode, mkS_readGpr, q10, q20]) ?_
  rw [ex_ldp64_gpr 8#5 9#5 0#5 (by decide) (by decide) (by decide) 0#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, q10, z]; exact R1 0 8 (by omega))
      (by simp only [upd_apply, BitVec.reduceEq, if_false, q10, z8]; exact R1 8 8 (by omega)),
    ex_ldp64_gpr 8#5 9#5 0#5 (by decide) (by decide) (by decide) 0#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, q20, z]; exact R2 0 8 (by omega))
      (by simp only [upd_apply, BitVec.reduceEq, if_false, q20, z8]; exact R2 8 8 (by omega)),
    pc4]
  -- ldp x10, x11, [x1]
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 6 0x10588 0xa9402c2a#32
    (.ldp .W64 false (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 1#5) 0#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) (by simp [leakedValues, evalAddrMode, mkS_readGpr, q11, q21]) ?_
  rw [ex_ldp64_gpr 10#5 11#5 1#5 (by decide) (by decide) (by decide) 0#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, q11, z]; exact S1 0 8 (by omega))
      (by simp only [upd_apply, BitVec.reduceEq, if_false, q11, z8]; exact S1 8 8 (by omega)),
    ex_ldp64_gpr 10#5 11#5 1#5 (by decide) (by decide) (by decide) 0#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, q21, z]; exact S2 0 8 (by omega))
      (by simp only [upd_apply, BitVec.reduceEq, if_false, q21, z8]; exact S2 8 8 (by omega)),
    pc4]
  -- eor x8, x8, x10
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 7 0x1058c 0xca0a0108#32
    (.logicalShift .W64 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  obtain ⟨u1, g1⟩ := x_eor64 (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x1058c) _
    c1.sp _ c1.mem c1.vregs.regs 8#5 8#5 10#5 (by decide)
  rw [g1]
  obtain ⟨u2, g2⟩ := x_eor64 (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x1058c) _
    c1.sp _ c2.mem c2.vregs.regs 8#5 8#5 10#5 (by decide)
  rw [g2, pc4]
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 8 0x10590 0xca0b0129#32
    (.logicalShift .W64 .EOR (.gpr 9#5) (.gpr 9#5) (.gpr 11#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  obtain ⟨u3, g3⟩ := x_eor64 (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x10590) _
    c1.sp _ c1.mem c1.vregs.regs 9#5 9#5 11#5 (by decide)
  rw [g3]
  obtain ⟨u4, g4⟩ := x_eor64 (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x10590) _
    c1.sp _ c2.mem c2.vregs.regs 9#5 9#5 11#5 (by decide)
  rw [g4, pc4]
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 9 0x10594 0xaa090108#32
    (.logicalShift .W64 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  obtain ⟨u5, g5⟩ := x_orr64 (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x10594) _
    c1.sp _ c1.mem c1.vregs.regs 8#5 8#5 9#5 (by decide)
  rw [g5]
  obtain ⟨u6, g6⟩ := x_orr64 (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x10594) _
    c1.sp _ c2.mem c2.vregs.regs 8#5 8#5 9#5 (by decide)
  rw [g6, pc4]
  -- mov x0, #1
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 10 0x10598 0xd2800020#32
    (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl)
    rfl ?_
  rw [ex_movz64 0#5 (by decide), ex_movz64 0#5 (by decide), pc4]
  -- cmp x8, #0
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 11 0x1059c 0xf100011f#32
    (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0#12 false) (by rfl) (by decide) (by decide +kernel)
    (by rfl) rfl ?_
  rw [ex_cmp_imm 8#5 (by decide), ex_cmp_imm 8#5 (by decide), pc4]
  -- csel x0, xzr, x0, eq
  refine rstepS hc run1 run2 hP hC1 hC2 s_CRYPTO_memcmp 12 0x105a0 0x9a8003e0#32
    (.condSelect .W64 .CSEL (.gpr 0#5) .xzr (.gpr 0#5) .EQ) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  obtain ⟨u7, g7⟩ := x_csel (evalSvc (P pl ex).svc) c1 (pl.base + BitVec.ofNat 64 0x105a0) _
    c1.sp _ c1.mem c1.vregs.regs 0#5 0#5 0#5 .EQ (by decide)
  rw [g7]
  obtain ⟨u8, g8⟩ := x_csel (evalSvc (P pl ex).svc) c2 (pl.base + BitVec.ofNat 64 0x105a0) _
    c1.sp _ c2.mem c2.vregs.regs 0#5 0#5 0#5 .EQ (by decide)
  rw [g8, pc4]
  refine retStep hc hP run1 run2 hC1 hC2 done 13 0x105a4 (by rfl) (by decide)
    (by decide +kernel) _ _ _ _ ?_ ?_
  all_goals repeat' (first | assumption | refine keeps_upd ?_ _ _ (by decide))

end AesGcmCtMemcmp
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "CRYPTO_memcmp" 3 memcmpPre memcmpPub memcmpPost :=
  AesGcmCtMemcmp.memcmp_ct
