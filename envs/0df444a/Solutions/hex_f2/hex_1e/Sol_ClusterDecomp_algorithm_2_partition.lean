-- Prove2me | solution 1 for ClusterDecomp.algorithm_2_partition
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:09:37.409071+00:00
-- url     : https://prove2.me/submissions/f2c9ff54-ec14-4d61-9fe8-14622a487b9a

import Mathlib
import Definitions.hex_fa.hex_ac.Def_ClusterDecomp_Alg2Run

open Finset
open scoped ENNReal

namespace ClusterDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem alg2_tree_inv (G : WGraph V) {k : ℕ} (B : Fin k → Finset V)
    (hB : Pairwise fun a b => Disjoint (B a) (B b)) (αa : ℝ) :
    ∀ t : Tree k V, IsRun G B αa t → unionB B t.I ⊆ t.X →
      (∀ j, j ∉ t.I → t.part j = ∅) ∧ (∀ j ∈ t.I, B j ⊆ t.part j) ∧
      (Pairwise fun a b => Disjoint (t.part a) (t.part b)) ∧ univ.biUnion t.part = t.X := by
  intro t
  induction t with
  | leaf i X =>
    intro _ hsub
    simp only [Tree.I, Tree.X, unionB, singleton_biUnion] at hsub
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun a b hab => ?_, ?_⟩
    · simp only [Tree.I, mem_singleton] at hj; simp [Tree.part, hj]
    · simp only [Tree.I, mem_singleton] at hj; subst hj; simpa [Tree.part] using hsub
    · simp only [Tree.part]
      by_cases ha : a = i
      · subst ha; simp [Ne.symm hab]
      · simp [ha]
    · ext v
      simp only [Tree.part, Tree.X, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨a, h⟩
        split_ifs at h
        · exact h
        · simp at h
      · intro h; exact ⟨i, by simp [h]⟩
  | node X L R ihL ihR =>
    intro hrun hsub
    obtain ⟨hdis, -, ⟨S, -, hLX, hRX⟩, hrL, hrR⟩ := hrun
    replace hsub : unionB B L.I ∪ unionB B R.I ⊆ X := by
      simpa only [Tree.I, Tree.X, unionB, union_biUnion] using hsub
    have hBdis : Disjoint (unionB B L.I) (unionB B R.I) := by
      unfold unionB
      rw [disjoint_biUnion_left]; intro a ha
      rw [disjoint_biUnion_right]; intro b hb
      exact hB (fun h => disjoint_left.mp hdis ha (h ▸ hb))
    have hLsub : L.X ⊆ X := by
      rw [hLX]; intro v hv
      rcases mem_union.mp hv with h | h
      · exact hsub (mem_union_left _ h)
      · obtain ⟨u, -, rfl⟩ := mem_map.mp h
        exact (mem_sdiff.mp u.2).1
    have hL := ihL hrL (by rw [hLX]; exact subset_union_left)
    have hR := ihR hrR (by
      rw [hRX]; intro v hv
      refine mem_sdiff.mpr ⟨hsub (mem_union_right _ hv), fun hv' => ?_⟩
      rw [hLX] at hv'
      rcases mem_union.mp hv' with h | h
      · exact disjoint_left.mp hBdis h hv
      · obtain ⟨u, -, rfl⟩ := mem_map.mp h
        exact (mem_sdiff.mp u.2).2 (mem_union_right _ hv))
    obtain ⟨hL1, hL2, hL3, hL4⟩ := hL
    obtain ⟨hR1, hR2, hR3, hR4⟩ := hR
    have hLp : ∀ a, L.part a ⊆ L.X := fun a => hL4 ▸ subset_biUnion_of_mem _ (mem_univ a)
    have hRp : ∀ a, R.part a ⊆ R.X := fun a => hR4 ▸ subset_biUnion_of_mem _ (mem_univ a)
    have hLR : Disjoint L.X R.X := by rw [hRX]; exact disjoint_sdiff
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun a b hab => ?_, ?_⟩
    · simp only [Tree.I, mem_union, not_or] at hj
      simp [Tree.part, hL1 j hj.1, hR1 j hj.2]
    · simp only [Tree.part]
      rcases mem_union.mp hj with h | h
      · exact (hL2 j h).trans subset_union_left
      · exact (hR2 j h).trans subset_union_right
    · simp only [Tree.part, disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hL3 hab, (hLR.mono (hLp b) (hRp a)).symm⟩,
        ⟨hLR.mono (hLp a) (hRp b), hR3 hab⟩⟩
    · simp only [Tree.part, Tree.X]
      rw [biUnion_union, hL4, hR4, hRX, union_sdiff_of_subset hLsub]

end ClusterDecomp

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : ClusterDecomp.WGraph V) {k : ℕ} (_hk : 2 ≤ k)
    (B : Fin k → Finset V) (hB : Pairwise fun a b => Disjoint (B a) (B b))
    (_hB0 : ∀ i, 0 < G.vol (B i)) {P : Fin k → Finset V} (hP : ClusterDecomp.Alg2Run G B P) :
    (Pairwise fun a b => Disjoint (P a) (P b)) ∧ univ.biUnion P = univ ∧ ∀ i, B i ⊆ P i := by
  obtain ⟨T, ⟨hI, hX, hrun⟩, hPT⟩ := hP
  obtain ⟨-, h2, h3, h4⟩ := ClusterDecomp.alg2_tree_inv G B hB _ T hrun (by rw [hX]; exact subset_univ _)
  have hPe : P = T.part := funext hPT
  subst hPe
  exact ⟨h3, by rw [h4, hX], fun i => h2 i (by rw [hI]; exact mem_univ i)⟩
