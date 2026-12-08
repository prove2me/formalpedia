-- Prove2me | solution 1 for FactoredSpaceModels.soundness_completeness
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:14:13.692129+00:00
-- url     : https://prove2.me/submissions/b542a54a-ed92-42e4-823e-4db53bd76774

import Theorems.hex_79.hex_eb.Thm_FactoredSpaceModels_history_union_events_set
import Theorems.hex_83.hex_07.Thm_FactoredSpaceModels_soundness_events
import Theorems.hex_af.hex_19.Thm_FactoredSpaceModels_completeness_events

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : FactoredSpace I}

private theorem mem_history_iff_exists_event {α : Type*}
    (X : Ω → α) (C : Set Ω) (i : I) :
    i ∈ ℋ X C ↔ ∃ x, i ∈ ℋₑ {ω | X ω = x} C := by
  change i ∈ (ℋ X C : Set I) ↔ _
  rw [history_union_events_set]
  simp only [Set.mem_iUnion, Finset.mem_coe]

variable [∀ i, Fintype (Ω.Factor i)]

theorem solution {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    StructIndep X Y Z ↔
    ∀ P : PMF Ω, Factorizes P → CondIndep P X Y Z := by
  constructor
  · intro hSI P hP x y z
    apply soundness_events _ _ _ ?_ P hP
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hx := (mem_history_iff_exists_event X {ω | Z ω = z} i).mpr
      ⟨x, (Finset.mem_inter.mp hi).1⟩
    have hy := (mem_history_iff_exists_event Y {ω | Z ω = z} i).mpr
      ⟨y, (Finset.mem_inter.mp hi).2⟩
    exact Finset.notMem_empty i ((hSI z) ▸ Finset.mem_inter.mpr ⟨hx, hy⟩)
  · intro hPI z
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨x, hx⟩ := (mem_history_iff_exists_event X {ω | Z ω = z} i).mp
      (Finset.mem_inter.mp hi).1
    obtain ⟨y, hy⟩ := (mem_history_iff_exists_event Y {ω | Z ω = z} i).mp
      (Finset.mem_inter.mp hi).2
    have huniv : ∀ P : PMF Ω, Factorizes P →
        CondIndepEvents P {ω | X ω = x} {ω | Y ω = y} {ω | Z ω = z} :=
      fun P hP => hPI P hP x y z
    exact Finset.notMem_empty i
      (completeness_events _ _ _ huniv ▸ Finset.mem_inter.mpr ⟨hx, hy⟩)
