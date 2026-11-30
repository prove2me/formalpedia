-- Prove2me | solution 1 for MeasureTheory.mem_fst_image_iInter_iUnion_prod_iff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:20:02.807132+00:00
-- url     : https://prove2.me/submissions/8780ce6c-594c-4b3b-a906-88a3816b8074

import Theorems.hex_02.hex_cc.Thm_PiNat_isCompactSystem_cylinders
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Analytic sets of a Polish space as analytic sets for a paving

We prove that in a Polish space, the analytic sets (`MeasureTheory.AnalyticSet`, the continuous
images of `ℕ → ℕ`) are the sets that are analytic for the paving of closed sets
(`MeasureTheory.IsPavingAnalytic`).

## Main statements

* `PiNat.isCompactSystem_cylinder_inter`: the intersections of the cylinders of `Π n, E n` with a
  closed set form a compact system.
* `MeasureTheory.AnalyticSet.isPavingAnalytic_isClosed`: in a Hausdorff space, an analytic set is
  analytic for the paving of closed sets.
* `MeasureTheory.AnalyticSet.prod`: the product of two analytic sets is analytic.
* `MeasureTheory.IsPavingAnalytic.analyticSet`: in a Hausdorff space, a set that is analytic for a
  paving of analytic sets is analytic.
* `MeasureTheory.analyticSet_iff_isPavingAnalytic_isClosed`: in a Polish space, a set is analytic
  if and only if it is analytic for the paving of closed sets.

## Implementation notes

For the first direction, we write an analytic set `s` as the range of a continuous map
`f : (ℕ → ℕ) → X`. The graph of `f` is the intersection over `n` of the unions of the products
`closure (f '' C) ×ˢ C`, where `C` ranges over the cylinders of length `n`. The cylinders form a
compact system, and `s` is the projection of the graph.

For the converse, we write `s` as the projection of `⋂ n, ⋃ m, A n m ×ˢ K n m`. A point `x` is in
`s` if and only if there is `σ : ℕ → ℕ` such that `x ∈ A n (σ n)` for all `n` and the sets
`K n (σ n)` have a common point. Since the sets `K n m` belong to a compact system, the second
condition defines a closed set `S` of sequences. Hence `s` is the projection of the set
`⋂ n, ⋃ m, A n m ×ˢ {σ ∈ S | σ n = m}`, which is analytic.
-/


open Set Filter Topology

/-! ### Cylinders in spaces of sequences -/

namespace PiNat

open Set Topology

variable {E : ℕ → Type*}

end PiNat

open MeasureTheory



variable {𝓧 𝓚 : Type*} {q : Set (Set 𝓚)}


theorem solution (hq : IsCompactSystem q) {A : ℕ → ℕ → Set 𝓧}
    {K : ℕ → ℕ → Set 𝓚} (hK : ∀ n m, K n m ∈ q) {x : 𝓧} :
    x ∈ Prod.fst '' ⋂ n, ⋃ m, A n m ×ˢ K n m ↔
      ∃ σ : ℕ → ℕ, (∀ N, (Set.dissipate (fun n ↦ K n (σ n)) N).Nonempty) ∧
        ∀ n, x ∈ A n (σ n) := by
  simp only [Set.mem_image, Set.mem_iInter, Set.mem_iUnion, Set.mem_prod, Prod.exists,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨k, hk⟩
    choose σ hσA hσK using hk
    exact ⟨σ, fun N ↦ ⟨k, Set.mem_dissipate.mpr fun n _ ↦ hσK n⟩, hσA⟩
  · rintro ⟨σ, hσ, hσA⟩
    obtain ⟨k, hk⟩ := hq.nonempty_iInter (C := fun n ↦ K n (σ n)) (fun n ↦ hK n (σ n)) hσ
    exact ⟨k, fun n ↦ ⟨σ n, hσA n, Set.mem_iInter.mp hk n⟩⟩
