-- Prove2me | solution 1 for MindUploadOpen.SparseDimensions.intersection_complete_closed_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T18:11:21.8924+00:00
-- url     : https://prove2.me/submissions/d1ffa3c2-5675-4ec5-ba9c-07bb1f14a4a6

import Definitions.hex_61.hex_92.Def_MOP_SparseDimensions
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
set_option maxHeartbeats 500000

private noncomputable def p2m_word {n d : ℕ} (U : Fin n → Set (Space d))
    (x : Space d) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => x ∈ U i)

private theorem p2m_word_mem {n d : ℕ} (U : Fin n → Set (Space d))
    (x : Space d) (i : Fin n) : i ∈ p2m_word U x ↔ x ∈ U i := by
  classical
  simp [p2m_word]

private theorem p2m_word_occurs {n d : ℕ} (U : Fin n → Set (Space d))
    (x : Space d) : p2m_word U x ∈ codeOf U :=
  ⟨x, fun i => (p2m_word_mem U x i).symm⟩

private theorem p2m_inter_words {n : ℕ} {C : Code n} (hC : IntersectionComplete C)
    (b : Finset (Fin n)) (hb : b ∈ C) (A : Finset (Finset (Fin n))) (hA : ∀ t ∈ A, t ∈ C) :
    ∃ z ∈ C, ∀ i, i ∈ z ↔ i ∈ b ∧ ∀ t ∈ A, i ∈ t := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨b, hb, fun i => by simp⟩
  | @insert a A ha ih =>
    obtain ⟨z, hz, he⟩ := ih (fun t ht => hA t (Finset.mem_insert_of_mem ht))
    refine ⟨z ∩ a, hC z hz a (hA a (Finset.mem_insert_self a A)), fun i => ?_⟩
    simp only [Finset.mem_inter, he, Finset.forall_mem_insert]
    tauto

private theorem p2m_erode_closed {E : Type} [PseudoMetricSpace E] (U : Set E) (r : ℝ) :
    IsClosed {x | Metric.ball x r ⊆ U} := by
  have he : {x | Metric.ball x r ⊆ U} =
      ⋂ y : {y // y ∉ U}, {x | r ≤ dist (y : E) x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.subset_def, Metric.mem_ball]
    constructor
    · intro h y
      exact le_of_not_gt (fun hh => y.2 (h y hh))
    · intro h y hy
      by_contra hn
      exact (not_lt_of_ge (h ⟨y,hn⟩)) hy
  rw [he]
  exact isClosed_iInter (fun y => isClosed_le continuous_const (continuous_const.dist continuous_id))

private theorem p2m_erode_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : Convex ℝ U) (r : ℝ) :
    Convex ℝ {x | Metric.ball x r ⊆ U} := by
  intro x hx y hy a b ha hb hab z hz
  let c := a • x + b • y
  let w := z-c
  have hw : ‖w‖ < r := by
    simpa only [Metric.mem_ball, dist_eq_norm, w, c] using hz
  have hxb : x+w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw
  have hyb : y+w ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw
  have h := hU (hx hxb) (hy hyb) ha hb hab
  have he : a • (x+w) + b • (y+w) = z := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    change c + (z-c) = z
    abel
  exact he ▸ h

theorem solution (n d : ℕ) (_hd : 1 ≤ d) (C : Code n) (_hEmpty : ∅ ∈ C)
    (hComplete : IntersectionComplete C) (hOpen : OpenConvexIn n d C) :
    ClosedConvexIn n d C := by
  classical
  obtain ⟨U, hU, hUC⟩ := hOpen
  have hrep (s : C) : ∃ x : Space d, ∀ i : Fin n, x ∈ U i ↔ i ∈ s.val :=
    hUC ▸ s.property
  choose x hx using hrep
  have hrad (k : C × Fin n) : ∃ r > (0:ℝ), k.2 ∈ k.1.val →
      Metric.ball (x k.1) r ⊆ U k.2 := by
    by_cases hi : k.2 ∈ k.1.val
    · obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (hU k.2).1 _ ((hx k.1 k.2).mpr hi)
      exact ⟨r,hr,fun _ => hb⟩
    · exact ⟨1,zero_lt_one,fun h => (hi h).elim⟩
  choose rad hpos hball using hrad
  letI : Fintype C := Fintype.ofFinite C
  let A : Finset ℝ := insert 1 (Finset.univ.image rad)
  have hA : A.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let r := A.min' hA
  have hr : 0 < r := by
    have hm := Finset.min'_mem A hA
    change r ∈ insert 1 (Finset.univ.image rad) at hm
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
      exact he ▸ hpos k
  have hle (k : C × Fin n) : r ≤ rad k :=
    Finset.min'_le A _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  let V (i : Fin n) : Set (Space d) := {y | Metric.ball y r ⊆ U i}
  refine ⟨V, fun i => ⟨p2m_erode_closed (U i) r, p2m_erode_convex (U i) (hU i).2 r⟩, ?_⟩
  ext s
  constructor
  · rintro ⟨z,hz⟩
    let B : Set (Finset (Fin n)) := {w | ∃ y ∈ Metric.ball z r, w = p2m_word U y}
    let F := B.toFinite.toFinset
    have hF (t : Finset (Fin n)) : t ∈ F ↔ ∃ y ∈ Metric.ball z r, t = p2m_word U y := by
      simp [F,B]
    have hm (t : Finset (Fin n)) (ht : t ∈ F) : t ∈ C := by
      obtain ⟨y,_,rfl⟩ := (hF t).mp ht
      rw [← hUC]
      exact p2m_word_occurs U y
    let b := p2m_word U z
    have hb : b ∈ C := by rw [← hUC]; exact p2m_word_occurs U z
    obtain ⟨t, ht, he⟩ := p2m_inter_words hComplete b hb F hm
    have hts : t = s := by
      ext i
      rw [he, ← hz i]
      change (i ∈ b ∧ ∀ u ∈ F, i ∈ u) ↔ Metric.ball z r ⊆ U i
      constructor
      · intro h y hy
        exact (p2m_word_mem U y i).mp (h.2 _ ((hF _).mpr ⟨y,hy,rfl⟩))
      · intro h
        refine ⟨(p2m_word_mem U z i).mpr (h (Metric.mem_ball_self hr)), ?_⟩
        intro u hu
        obtain ⟨y,hy,rfl⟩ := (hF u).mp hu
        exact (p2m_word_mem U y i).mpr (h hy)
    exact hts ▸ ht
  · intro hs
    let s' : C := ⟨s,hs⟩
    refine ⟨x s', fun i => ?_⟩
    change Metric.ball (x s') r ⊆ U i ↔ i ∈ s
    constructor
    · intro h
      exact (hx s' i).mp (h (Metric.mem_ball_self hr))
    · intro hi
      exact (Metric.ball_subset_ball (hle (s',i))).trans (hball (s',i) hi)
