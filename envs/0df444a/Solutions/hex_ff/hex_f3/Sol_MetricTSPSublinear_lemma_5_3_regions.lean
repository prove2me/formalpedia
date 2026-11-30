-- Prove2me | solution 1 for MetricTSPSublinear.lemma_5_3_regions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:23:52.196417+00:00
-- url     : https://prove2.me/submissions/6e69b25f-114b-4c35-84c2-998b9abd3bdf

import Mathlib

theorem solution {X V : Type} [MetricSpace X] (S : Set V) (ι : V → X) (d : V → V → ℝ)
    (hself : ∀ v, d v v = 0) (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (hdom : ∀ s ∈ S, ∀ t ∈ S, dist (ι s) (ι t) ≤ d s t) :
    (∀ s ∈ S, {x : X | ∀ t ∈ S, dist x (ι t) ≤ d s t} = {ι s}) ∧
    (∀ v, ∀ s ∈ S, ∀ t ∈ S, dist (ι s) (ι t) ≤ d v s + d v t) ∧
    (∀ u v, ∀ x ∈ {x : X | ∀ t ∈ S, dist x (ι t) ≤ d u t}, ∀ s ∈ S, dist x (ι s) ≤ d u v + d v s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      have := hx s hs
      rw [hself] at this
      exact dist_le_zero.1 this
    · rintro rfl t ht
      exact hdom s hs t ht
  · intro v s hs t ht
    calc dist (ι s) (ι t) ≤ d s t := hdom s hs t ht
      _ ≤ d s v + d v t := htri s v t
      _ = d v s + d v t := by rw [hsymm s v]
  · intro u v x hx s hs
    exact (hx s hs).trans (htri u v s)
