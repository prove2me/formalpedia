-- Prove2me | solution 1 for ProjSchedTW.ActiveSchedules.exists_active_optimal
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:34:07.994768+00:00
-- url     : https://prove2.me/submissions/00319010-fed6-486b-8ccf-388730f218c8

import Mathlib
import Definitions.hex_3d.hex_a9.Def_ProjSchedTW_ActiveSchedules_Project
import Definitions.hex_11.hex_98.Def_ProjSchedTW_ActiveSchedules_Shifts
set_option autoImplicit false
namespace ProjSchedTW.ActiveSchedules

lemma poly_closed {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2))) :
    IsClosed (orderPolyhedron P O) := by
  have : orderPolyhedron P O = {S | S 0 = 0} ∩ (⋂ i, {S | 0 ≤ S i}) ∩
      (⋂ e ∈ P.E, {S : Fin (n + 2) → ℝ | (P.δ e.1 e.2 : ℝ) ≤ S e.2 - S e.1}) ∩
      (⋂ e ∈ O, {S : Fin (n + 2) → ℝ | S e.1 + (P.p e.1 : ℝ) ≤ S e.2}) := by
    ext S
    simp only [orderPolyhedron, timeFeasibleSet, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_iInter]
    tauto
  rw [this]
  refine (((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_biInter fun e _ => isClosed_le continuous_const
      ((continuous_apply _).sub (continuous_apply _)))).inter
    (isClosed_biInter fun e _ => isClosed_le
      ((continuous_apply _).add continuous_const) (continuous_apply _))

lemma poly_inf {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    {S S' : Fin (n + 2) → ℝ} (h : S ∈ orderPolyhedron P O) (h' : S' ∈ orderPolyhedron P O) :
    S ⊓ S' ∈ orderPolyhedron P O := by
  obtain ⟨⟨a0, a1, a2⟩, a3⟩ := h
  obtain ⟨⟨b0, b1, b2⟩, b3⟩ := h'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [a0, b0]
  · intro i; simp [a1 i, b1 i]
  · intro e he
    have c1 := a2 e he
    have c2 := b2 e he
    simp only [Pi.inf_apply]
    rcases le_total (S e.1) (S' e.1) with h | h <;> rcases le_total (S e.2) (S' e.2) with h' | h'
    · rw [min_eq_left h, min_eq_left h']; exact c1
    · rw [min_eq_left h, min_eq_right h']; linarith
    · rw [min_eq_right h, min_eq_left h']; linarith
    · rw [min_eq_right h, min_eq_right h']; exact c2
  · intro e he
    have c1 := a3 e he
    have c2 := b3 e he
    simp only [Pi.inf_apply]
    rcases le_total (S e.1) (S' e.1) with h | h
    · rw [min_eq_left h]; exact le_min c1 (by linarith)
    · rw [min_eq_right h]; exact le_min (by linarith) c2

lemma poly_feasible {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hS : S ∈ feasibleSet P) : orderPolyhedron P (scheduleOrder P S) ⊆ feasibleSet P := by
  intro S' hS'
  refine ⟨hS'.1, hS'.1.1, hS'.1.2.1, fun k t ht => ?_⟩
  classical
  by_cases hA : (activeSet P S' t).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (activeSet P S' t) S hA
    have hsub : activeSet P S' t ⊆ activeSet P S (S m) := by
      intro i hi
      have hi' := hi
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hm ⊢
      refine ⟨hmax i hi, ?_⟩
      by_cases him : i = m
      · subst him; exact lt_add_of_pos_right _ (by
          have := lt_of_le_of_lt hi'.1 hi'.2
          have hp : (0 : ℝ) < P.p i := by linarith
          exact hp)
      · by_contra hnot
        push Not at hnot
        have hord : (i, m) ∈ scheduleOrder P S := by
          refine ⟨him, ?_⟩
          simpa using hnot
        have := hS'.2 _ hord
        simp only at this
        linarith [hm.1, hm.2, hi'.1, hi'.2]
    have h0 : 0 ≤ S m := hS.1.2.1 m
    calc usage P S' k t = ∑ i ∈ activeSet P S' t, P.r i k := rfl
      _ ≤ ∑ i ∈ activeSet P S (S m), P.r i k :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ P.R k := hS.2.2.2 k _ h0
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    simp [usage, hA]



lemma feasible_eq {n : ℕ} {K : Type} (P : Project n K) :
    feasibleSet P = ⋃ O ∈ scheduleOrder P '' feasibleSet P, orderPolyhedron P O := by
  ext S
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · intro hS
    exact ⟨scheduleOrder P S, ⟨S, hS, rfl⟩, ⟨hS.1, fun e he => he.2⟩⟩
  · rintro ⟨O, ⟨S₀, hS₀, rfl⟩, hS⟩
    exact poly_feasible P hS₀ hS

lemma feasible_closed {n : ℕ} {K : Type} (P : Project n K) : IsClosed (feasibleSet P) := by
  rw [feasible_eq P]
  exact (Set.toFinite _).isClosed_biUnion fun O _ => poly_closed P O

lemma exists_best {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    {T : Fin (n + 2) → ℝ} (hT : T ∈ orderPolyhedron P O) :
    ∃ M ∈ orderPolyhedron P O, ∀ S' ∈ orderPolyhedron P O, M (Fin.last (n + 1)) ≤ S' (Fin.last (n + 1)) := by
  have hc : IsCompact (orderPolyhedron P O ∩ Set.Icc (0 : Fin (n + 2) → ℝ) T) :=
    isCompact_Icc.inter_left (poly_closed P O)
  obtain ⟨M, hM, hmin⟩ := hc.exists_isMinOn ⟨T, hT, fun i => hT.1.2.1 i, le_rfl⟩
    (continuous_apply (Fin.last (n + 1))).continuousOn
  refine ⟨M, hM.1, fun S' hS' => ?_⟩
  have hk : S' ⊓ T ∈ orderPolyhedron P O ∩ Set.Icc (0 : Fin (n + 2) → ℝ) T :=
    ⟨poly_inf P O hS' hT, fun i => le_inf (hS'.1.2.1 i) (hT.1.2.1 i), inf_le_right⟩
  have := hmin hk
  simp only [Set.mem_setOf_eq] at this
  exact this.trans (inf_le_left (a := S' (Fin.last (n + 1))) (b := T (Fin.last (n + 1))))

theorem main {n : ℕ} {K : Type} (P : Project n K)
    (h : (feasibleSet P).Nonempty) :
    ∃ S : Fin (n + 2) → ℝ, Minimal (· ∈ feasibleSet P) S ∧ IsActive P S ∧ IsOptimal P S := by
  classical
  have key : ∀ O ∈ scheduleOrder P '' feasibleSet P, ∃ M, M ∈ orderPolyhedron P O ∧
      ∀ S' ∈ orderPolyhedron P O, M (Fin.last (n + 1)) ≤ S' (Fin.last (n + 1)) := by
    rintro O ⟨T, hT, rfl⟩
    exact exists_best P _ (T := T) ⟨hT.1, fun e he => he.2⟩
  choose! g hg1 hg2 using key
  obtain ⟨O0, hO0, hmin⟩ := Set.exists_min_image (scheduleOrder P '' feasibleSet P)
    (fun O => g O (Fin.last (n + 1))) (Set.toFinite _) (h.image _)
  have hS1f : g O0 ∈ feasibleSet P := by
    obtain ⟨T, hT, rfl⟩ := hO0
    exact poly_feasible P hT (hg1 _ ⟨T, hT, rfl⟩)
  have hS1o : ∀ S' ∈ feasibleSet P, g O0 (Fin.last (n + 1)) ≤ S' (Fin.last (n + 1)) := by
    intro S' hS'
    have hm : scheduleOrder P S' ∈ scheduleOrder P '' feasibleSet P := ⟨S', hS', rfl⟩
    exact (hmin _ hm).trans (hg2 _ hm S' ⟨hS'.1, fun e he => he.2⟩)
  set S1 := g O0 with hS1
  have hc : IsCompact (feasibleSet P ∩ Set.Icc (0 : Fin (n + 2) → ℝ) S1) :=
    isCompact_Icc.inter_left (feasible_closed P)
  obtain ⟨S, hS, hSmin⟩ := hc.exists_isMinOn ⟨S1, hS1f, fun i => hS1f.1.2.1 i, le_rfl⟩
    (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)).continuousOn
  have hmin' : Minimal (· ∈ feasibleSet P) S := by
    refine ⟨hS.1, fun S' hS'f hle => ?_⟩
    have hmem : S' ∈ feasibleSet P ∩ Set.Icc (0 : Fin (n + 2) → ℝ) S1 :=
      ⟨hS'f, fun i => hS'f.1.2.1 i, hle.trans hS.2.2⟩
    have h1 : ∑ i, S i ≤ ∑ i, S' i := hSmin hmem
    intro i
    by_contra hlt
    push Not at hlt
    have : ∑ i, S' i < ∑ i, S i :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
    linarith
  refine ⟨S, hmin', ⟨hS.1, ?_⟩, hS.1, fun S' hS' => ?_⟩
  · rintro ⟨S', ⟨_, hS'f, _⟩, hle, hne⟩
    exact hne (funext fun i => le_antisymm (hle i) (hmin'.2 hS'f hle i))
  · exact (hS.2.2 (Fin.last (n + 1))).trans (hS1o S' hS')

end ProjSchedTW.ActiveSchedules

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.ActiveSchedules.Project n K)
    (h : (ProjSchedTW.ActiveSchedules.feasibleSet P).Nonempty) :
    ∃ S : Fin (n + 2) → ℝ, Minimal (· ∈ ProjSchedTW.ActiveSchedules.feasibleSet P) S ∧
      ProjSchedTW.ActiveSchedules.IsActive P S ∧ ProjSchedTW.ActiveSchedules.IsOptimal P S :=
  ProjSchedTW.ActiveSchedules.main P h
