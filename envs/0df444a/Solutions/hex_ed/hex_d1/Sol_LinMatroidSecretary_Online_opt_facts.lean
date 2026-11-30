-- Prove2me | solution 1 for LinMatroidSecretary.Online.opt_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:57:31.196666+00:00
-- url     : https://prove2.me/submissions/e9faab0e-0d5f-4031-9db0-ffa8b7cd4b20

import Mathlib
import Definitions.hex_6f.hex_5f.Def_LinMatroidSecretary_Online_Setting

open LinMatroidSecretary.Online

namespace OPTFacts

theorem indep_iff {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [Finite ι] (v : ι → V) (I : Set ι) :
    (linMatroid (F := F) v).Indep I ↔ LinearIndepOn F v I := by
  unfold linMatroid linIndepMatroid
  rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinite_indep]

theorem ground {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [Finite ι] (v : ι → V) : (linMatroid (F := F) v).E = Set.univ := by
  unfold linMatroid linIndepMatroid
  rfl

theorem mem_closure {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [Finite ι] (v : ι → V) (S : Set ι) (x : ι) :
    x ∈ (linMatroid (F := F) v).closure S ↔ v x ∈ Submodule.span F (v '' S) := by
  set M := linMatroid (F := F) v
  have hE : M.E = Set.univ := ground v
  obtain ⟨I, hI⟩ := M.exists_isBasis S (by rw [hE]; exact Set.subset_univ _)
  have hIi : LinearIndepOn F v I := (indep_iff v I).1 hI.indep
  have hspan : Submodule.span F (v '' I) = Submodule.span F (v '' S) := by
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono hI.subset)
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsI : s ∈ I
      · exact Submodule.subset_span ⟨s, hsI, rfl⟩
      · have hdep := hI.insert_dep ⟨hs, hsI⟩
        by_contra hnot
        apply hdep.not_indep
        rw [indep_iff]
        exact (linearIndepOn_insert hsI).2 ⟨hIi, hnot⟩
  rw [← hI.closure_eq_closure, hI.indep.mem_closure_iff', ← hspan]
  constructor
  · rintro ⟨-, h⟩
    by_cases hxI : x ∈ I
    · exact Submodule.subset_span ⟨x, hxI, rfl⟩
    · by_contra hnot
      exact hxI (h ((indep_iff v _).2 ((linearIndepOn_insert hxI).2 ⟨hIi, hnot⟩)))
  · intro h
    refine ⟨by rw [hE]; trivial, fun hins => ?_⟩
    by_contra hxI
    rw [indep_iff, linearIndepOn_insert hxI] at hins
    exact hins.2 h

end OPTFacts

theorem solution {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → V) :
    (linMatroid (F := F) v).E = Set.univ ∧
    (∀ (S : Set ι) (x : ι),
      x ∈ (linMatroid (F := F) v).closure S ↔ v x ∈ Submodule.span F (v '' S)) ∧
    (∀ (Y : Finset ι) (e : ι),
      e ∈ OPT F v Y ↔ e ∈ Y ∧ v e ∉ Submodule.span F (v '' {q | q ∈ Y ∧ e < q})) ∧
    (∀ Y : Finset ι, LinearIndepOn F v (OPT F v Y : Set ι)) := by
  have hmem : ∀ (Y : Finset ι) (e : ι),
      e ∈ OPT F v Y ↔ e ∈ Y ∧ v e ∉ Submodule.span F (v '' {q | q ∈ Y ∧ e < q}) := by
    intro Y e
    unfold OPT OrdinalMSP.Forbidden.opt
    simp only [Finset.mem_filter, OPTFacts.mem_closure]
  refine ⟨OPTFacts.ground v, OPTFacts.mem_closure v, hmem, ?_⟩
  intro Y
  classical
  have key : ∀ T : Finset ι, T ⊆ OPT F v Y → LinearIndepOn F v (T : Set ι) := by
    intro T
    induction T using Finset.induction_on_min with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hsub
      have has : a ∉ s := fun h => lt_irrefl a (ha a h)
      rw [Finset.coe_insert, linearIndepOn_insert (by exact_mod_cast has)]
      refine ⟨ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)), ?_⟩
      have haO := (hmem Y a).1 (hsub (Finset.mem_insert_self a s))
      intro hspan
      apply haO.2
      refine Submodule.span_mono (Set.image_mono ?_) hspan
      intro x hx
      have hxO : x ∈ OPT F v Y := hsub (Finset.mem_insert_of_mem hx)
      exact ⟨((hmem Y x).1 hxO).1, ha x hx⟩
  exact key _ subset_rfl
