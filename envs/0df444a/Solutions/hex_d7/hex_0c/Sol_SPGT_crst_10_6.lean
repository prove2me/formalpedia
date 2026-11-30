-- Prove2me | solution 1 for SPGT.crst_10_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:50:24.091208+00:00
-- url     : https://prove2.me/submissions/7596fd02-0e36-4f67-976c-ffdbc75fcba6

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_9b.hex_ce.Thm_SPGT_S10_hyperprism_local
import Theorems.hex_4a.hex_c2.Thm_SPGT_S10_hyperprism_end

open StrongPerfectGraph.Main SPGT SPGT.S10

theorem S10aux_decomp {V : Type*} (l : List V) (h : 2 ≤ l.length) :
    ∃ x m y, l = x :: (m ++ [y]) := by
  rcases l with _ | ⟨x, l'⟩
  · simp at h
  · rcases List.eq_nil_or_concat l' with h' | ⟨m, y, h'⟩
    · subst h'; simp at h
    · exact ⟨x, m, y, by simp [h']⟩

theorem S10aux_initial {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Fin 3 → List V) (hP : IsEvenPrism G P) :
    ∃ A C B : Fin 3 → Set V, IsHyperprism G A C B := by
  obtain ⟨⟨hpath, hdisj, hedge⟩, heven⟩ := hP
  have hlen : ∀ i, 3 ≤ (P i).length := by
    intro i
    obtain ⟨_, h2⟩ := hpath i
    obtain ⟨k, hk⟩ := heven i
    omega
  choose x m y hxmy using fun i => S10aux_decomp (P i) (by have := hlen i; omega)
  have hmne : ∀ i, m i ≠ [] := by
    intro i hm
    have := hlen i
    rw [hxmy i, hm] at this
    simp at this
  have hnd : ∀ i, (x i :: (m i ++ [y i])).Nodup := by
    intro i; rw [← hxmy i]; exact (hpath i).1.2.1
  have hx_notin : ∀ i, x i ∉ m i ∧ x i ≠ y i := by
    intro i
    have := hnd i
    rw [List.nodup_cons] at this
    simp only [List.mem_append, List.mem_singleton, not_or] at this
    exact this.1
  have hy_notin : ∀ i, y i ∉ m i := by
    intro i
    have := (List.nodup_cons.mp (hnd i)).2
    rw [List.nodup_append] at this
    intro hy
    exact this.2.2 _ hy _ (List.mem_singleton_self _) rfl
  have hmem : ∀ i v, v ∈ P i ↔ v = x i ∨ v ∈ m i ∨ v = y i := by
    intro i v
    rw [hxmy i]
    simp
  have hhead : ∀ i, (P i).head? = some (x i) := by intro i; rw [hxmy i]; rfl
  have hlast : ∀ i, (P i).getLast? = some (y i) := by
    intro i; rw [hxmy i, ← List.cons_append, List.getLast?_append]; simp
  refine ⟨fun i => {x i}, fun i => {v | v ∈ m i}, fun i => {y i}, ?_⟩
  have hS : ∀ i v, v ∈ hpS (fun i => {x i}) (fun i => {v | v ∈ m i}) (fun i => {y i}) i ↔
      v ∈ P i := by
    intro i v
    simp only [hpS, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, hmem]
    tauto
  have hrung : ∀ i, IsRung G {x i} {v | v ∈ m i} {y i} (P i) := by
    intro i
    refine ⟨(hpath i).1, ⟨x i, hhead i, rfl⟩, ⟨y i, hlast i, rfl⟩, ?_⟩
    intro v hv
    rw [hxmy i] at hv
    simpa using hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Set.singleton_nonempty _, ?_, Set.singleton_nonempty _⟩
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hmne i)
    exact ⟨w, hw⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_singleton_left]; exact (hx_notin i).1
    · rw [Set.disjoint_singleton_left]; exact (hx_notin i).2
    · rw [Set.disjoint_singleton_right]; exact hy_notin i
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    rw [hS] at hvi hvj
    exact hdisj i j hij v hvi hvj
  · intro i j hij u hu w hw
    rw [hS] at hu hw
    rw [hedge i j hij u hu w hw, hhead, hhead, hlast, hlast]
    simp only [Option.some.injEq, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩
  · intro i v hv
    exact ⟨P i, hrung i, (hS i v).mp hv⟩
  · exact ⟨P 0, hrung 0, heven 0⟩

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (h1 : ¬ AppearsK4Nondegenerate G) (hP : ContainsEvenPrism G) :
    IsNineVertexEvenPrism G ∨ IsProperTwoJoin G ∨ AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨P, hP⟩ := hP
  obtain ⟨A0, C0, B0, h0⟩ := S10aux_initial G P hP
  -- choose a hyperprism with the largest vertex set
  have hex : ∃ n, ∃ A C B : Fin 3 → Set V, IsHyperprism G A C B ∧ (hpV A C B).ncard = n :=
    ⟨_, A0, C0, B0, h0, rfl⟩
  have hbdd : ∀ n, (∃ A C B : Fin 3 → Set V, IsHyperprism G A C B ∧ (hpV A C B).ncard = n) →
      n ≤ Fintype.card V := by
    rintro n ⟨A, C, B, -, rfl⟩
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  let N := Nat.findGreatest
    (fun n => ∃ A C B : Fin 3 → Set V, IsHyperprism G A C B ∧ (hpV A C B).ncard = n)
    (Fintype.card V)
  obtain ⟨n0, hn0⟩ := hex
  have hN : ∃ A C B : Fin 3 → Set V, IsHyperprism G A C B ∧ (hpV A C B).ncard = N :=
    Nat.findGreatest_spec (P := fun n => ∃ A C B : Fin 3 → Set V,
      IsHyperprism G A C B ∧ (hpV A C B).ncard = n) (hbdd n0 hn0) hn0
  obtain ⟨A, C, B, hH, hcard⟩ := hN
  have hmax : ∀ A' C' B', IsHyperprism G A' C' B' → hpV A C B ⊆ hpV A' C' B' →
      hpV A' C' B' ⊆ hpV A C B := by
    intro A' C' B' hH' hsub
    have hle : (hpV A' C' B').ncard ≤ N :=
      Nat.le_findGreatest (hbdd _ ⟨A', C', B', hH', rfl⟩) ⟨A', C', B', hH', rfl⟩
    have := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]; exact hle)
    rw [this]
  rcases SPGT.S10.hyperprism_local G hG h1 A C B hH hmax with hb | hloc
  · exact Or.inr (Or.inr hb)
  · exact SPGT.S10.hyperprism_end G hG A C B hH hloc
