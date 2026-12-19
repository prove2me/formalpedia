-- Prove2me | solution 1 for RobustTechReg.reveal_stop_decomp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:39:29.81041+00:00
-- url     : https://prove2.me/submissions/f1c6dcb3-504f-4393-8c0a-f2bd85f5c989

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Theorems.hex_bc.hex_e8.Thm_RobustTechReg_stopLevel_filter_modification

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace RevDec

variable {L : TechSpace}

lemma stop_le_set {Ω : Type*} [m0 : MeasurableSpace Ω] (G : Filtration L.Lvl m0)
    {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel G ℓ) (d : L.Lvl) :
    MeasurableSet[G d] {ω | ℓ ω ≤ d} := by
  have h := hℓ d
  have e : {ω | ℓ ω ≤ d} = {ω | ((ℓ ω : L.Lvl) : WithTop L.Lvl) ≤ (d : WithTop L.Lvl)} := by
    ext ω; simp only [mem_setOf_eq, WithTop.coe_le_coe]
  rw [e]; exact h

lemma isStop_of {Ω : Type*} [m0 : MeasurableSpace Ω] (G : Filtration L.Lvl m0)
    {ℓ : Ω → L.Lvl} (h : ∀ d, MeasurableSet[G d] {ω | ℓ ω ≤ d}) : IsStopLevel G ℓ := by
  intro d
  have e : {ω | ((ℓ ω : L.Lvl) : WithTop L.Lvl) ≤ (d : WithTop L.Lvl)} = {ω | ℓ ω ≤ d} := by
    ext ω; simp only [mem_setOf_eq, WithTop.coe_le_coe]
  rw [e]; exact h d

end RevDec
end RobustTechReg

open RobustTechReg RobustTechReg.RevDec in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (hG : IsRightContinuous G)
    (τ : Ω → L.Lvl) (hτ : IsStopLevel G τ) (C : Set Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (hF : ∀ (l : L.Lvl) (B : Set Ω), MeasurableSet[F l] B ↔
      ∃ B1 B2 : Set Ω, MeasurableSet[G l] B1 ∧ MeasurableSet[G l] B2 ∧
        ∀ ω, (ω ∈ B ↔ ((ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B1) ∨ (¬ (ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B2)))
    (ℓ : Ω → L.Lvl) (hℓ : IsStopLevel F ℓ) :
    (∃ s' : Ω → L.Lvl, IsStopLevel G s' ∧ ∀ ω, ω ∉ C → s' ω = ℓ ω) ∧
      (∃ s'' : Ω → L.Lvl, IsStopLevel G s'' ∧ ∀ ω, ω ∈ C → s'' ω = ℓ ω) ∧
      IsStopLevel G (fun ω => min (ℓ ω) (τ ω)) := by
  classical
  have hm : ∀ l, ∃ B1 B2 : Set Ω, MeasurableSet[G l] B1 ∧ MeasurableSet[G l] B2 ∧
      ∀ ω, (ω ∈ {ω | ℓ ω ≤ l} ↔ ((ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B1) ∨
        (¬ (ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B2)) := fun l => (hF l _).1 (stop_le_set F hℓ l)
  choose B1 B2 h1 h2 e using hm
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s', hs', hs'eq⟩ := stopLevel_filter_modification G hG (𝓟 Cᶜ) ℓ fun l =>
      ⟨B2 l, h2 l, by
        refine eventually_principal.2 ?_
        intro ω hω
        apply propext
        have := e l ω
        change ω ∈ {ω | ℓ ω ≤ l} ↔ ω ∈ B2 l
        rw [this]
        have hn : ¬ (ω ∈ C ∧ τ ω ≤ l) := fun h => hω h.1
        tauto⟩
    exact ⟨s', hs', fun ω hω => (eventually_principal.1 hs'eq) ω hω⟩
  · obtain ⟨s'', hs'', hs''eq⟩ := stopLevel_filter_modification G hG (𝓟 C) ℓ fun l =>
      ⟨(B1 l ∩ {ω | τ ω ≤ l}) ∪ (B2 l ∩ {ω | τ ω ≤ l}ᶜ),
        ((h1 l).inter (stop_le_set G hτ l)).union ((h2 l).inter (stop_le_set G hτ l).compl), by
        refine eventually_principal.2 ?_
        intro ω hω
        apply propext
        have := e l ω
        change ω ∈ {ω | ℓ ω ≤ l} ↔ ω ∈ (B1 l ∩ {ω | τ ω ≤ l}) ∪ (B2 l ∩ {ω | τ ω ≤ l}ᶜ)
        rw [this]
        simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
        tauto⟩
    exact ⟨s'', hs'', fun ω hω => (eventually_principal.1 hs''eq) ω hω⟩
  · refine isStop_of G fun l => ?_
    have : {ω | min (ℓ ω) (τ ω) ≤ l} = {ω | τ ω ≤ l} ∪ (B2 l ∩ {ω | τ ω ≤ l}ᶜ) := by
      ext ω
      have := e l ω
      simp only [mem_setOf_eq] at this
      simp only [mem_setOf_eq, min_le_iff, mem_union, mem_inter_iff, mem_compl_iff, this]
      tauto
    rw [this]
    exact (stop_le_set G hτ l).union ((h2 l).inter (stop_le_set G hτ l).compl)

