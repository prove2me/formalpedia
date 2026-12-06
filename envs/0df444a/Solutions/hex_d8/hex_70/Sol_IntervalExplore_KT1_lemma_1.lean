-- Prove2me | solution 1 for IntervalExplore.KT1.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:49:29.341865+00:00
-- url     : https://prove2.me/submissions/2cd7f38f-968d-47b9-be7f-afd6bad3d74d

import Definitions.hex_bc.hex_6a.Def_IntervalExplore_KT1_GreedyMap

set_option autoImplicit false

namespace IntervalExplore.KT1

namespace L1

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] (W : World V) (A : Alg)

theorem step_eq (t : ℕ) (s : RunState V) :
    if s.mode = .active then
      (step W A t s).past = s.past ++ [observe W t s.position s.incoming]
    else step W A t s = s := by
  unfold step
  split_ifs with h1
  · dsimp only
    split
    · rfl
    · split_ifs <;> rfl
  · rfl

theorem past_mem (t : ℕ) : ∀ o ∈ (state W A t).past,
    ∃ s, o = observe W s (state W A s).position (state W A s).incoming := by
  induction t with
  | zero => intro o ho; simp [state] at ho
  | succ t ih =>
    intro o ho
    have h := step_eq W A t (state W A t)
    change o ∈ (step W A t (state W A t)).past at ho
    split_ifs at h with h1
    · rw [h, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | ho
      · exact ih o ho
      · exact ⟨t, ho⟩
    · rw [h] at ho; exact ih o ho

theorem past_ne (t : ℕ) : (state W A t).mode ≠ .active → (state W A t).past ≠ [] := by
  induction t with
  | zero => intro h; exact absurd rfl h
  | succ t ih =>
    intro hm
    have h := step_eq W A t (state W A t)
    change (step W A t (state W A t)).mode ≠ .active at hm
    change (step W A t (state W A t)).past ≠ []
    split_ifs at h with h1
    · rw [h]; simp
    · rw [h] at hm ⊢; exact ih hm

theorem hist_mem (t : ℕ) : ∀ o ∈ history W A t,
    ∃ s, o = observe W s (state W A s).position (state W A s).incoming := by
  intro o ho
  unfold history at ho
  dsimp only at ho
  split_ifs at ho with h1
  · rw [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | ho
    · exact past_mem W A t o ho
    · exact ⟨t, ho⟩
  · exact past_mem W A t o ho

theorem hist_ne (t : ℕ) : history W A t ≠ [] := by
  unfold history
  dsimp only
  split_ifs with h1
  · simp
  · exact past_ne W A t h1

theorem obs_own (s : ℕ) (v : V) (inc : Option ℕ) : (observe W s v inc).own = W.labels v := rfl

theorem obs_nb (s : ℕ) (v w : V) (inc : Option ℕ) (h : (W.dynamic.snapshot s).Adj v w) :
    W.labels w ∈ neighborIDs (observe W s v inc) := by
  classical
  unfold neighborIDs observe
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨W.labels w, W.ports.number v w, ⟨w, by convert h, rfl⟩, rfl⟩

end L1

open L1 in
theorem lemma_1' {V : Type} [Fintype V] [DecidableEq V] (W : World V)
    (A : Alg) (htree : CommonTree W.dynamic) (t : ℕ) :
    worldKnown W A t = worldVisited W A t → worldVisited W A t = Finset.univ := by
  classical
  intro hKV
  have memV : ∀ v, v ∈ worldVisited W A t ↔ ∃ o ∈ history W A t, o.own = W.labels v := by
    intro v
    unfold worldVisited visited
    simp
  have memK : ∀ v, W.labels v ∈ known (history W A t) → v ∈ worldVisited W A t := by
    intro v hv
    rw [← hKV]
    unfold worldKnown
    simpa using hv
  obtain ⟨H, hH, hle⟩ := htree
  -- a visited vertex
  obtain ⟨o0, ho0⟩ := List.exists_mem_of_ne_nil _ (hist_ne W A t)
  obtain ⟨s0, rfl⟩ := hist_mem W A t _ ho0
  have hv0 : (state W A s0).position ∈ worldVisited W A t :=
    (memV _).2 ⟨_, ho0, obs_own W _ _ _⟩
  rw [Finset.eq_univ_iff_forall]
  intro u
  by_contra hu
  obtain ⟨p⟩ := hH.connected.preconnected (state W A s0).position u
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑(worldVisited W A t) : Set V) hv0 hu
  apply hd2
  rw [Finset.mem_coe] at hd1 ⊢
  obtain ⟨o, ho, hown⟩ := (memV _).1 hd1
  obtain ⟨s, rfl⟩ := hist_mem W A t o ho
  rw [obs_own] at hown
  have hpos := W.labels.injective hown
  apply memK
  unfold known
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, List.mem_toFinset.2 ho, ?_⟩)
  apply obs_nb
  rw [hpos]
  exact hle s d.adj

end IntervalExplore.KT1

open IntervalExplore.KT1 in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (W : World V)
    (A : Alg) (hA : IsGreedyAlgorithm A)
    (hn : 3 ≤ Fintype.card V) (hm : Fintype.card V ≤ edgeCount W.graph)
    (htree : CommonTree W.dynamic) (t : ℕ) :
    worldKnown W A t = worldVisited W A t → worldVisited W A t = Finset.univ :=
  lemma_1' W A htree t

#print axioms solution
