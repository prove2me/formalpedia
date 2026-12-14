-- Prove2me | solution 3 for MatousekLP.Integrality.konig
-- status  : ACCEPTED   (prove)
-- author  : @Noah Amsel
-- created : 2026-12-14T03:37:38.133436+00:00
-- url     : https://prove2.me/submissions/30167243-e4e2-4e7e-a1e0-df85da8877a4

import Mathlib
import Theorems.hex_a5.hex_45.Thm_HallReps_CDR_theorem1_hall
import Theorems.hex_b6.hex_32.Thm_LefebvreLemmas_graph_matching_card_le_vertex_cover
import Definitions.hex_7d.hex_e7.Def_MatousekLP_Integrality_BipartiteGraph

/-!
# Bridge: Hall's theorem ⇒ König's theorem

Target: `MatousekLP.Integrality.konig` (d6915922). Sources: `HallReps.CDR.theorem1_hall`
(a545816e) and `LefebvreLemmas.graph_matching_card_le_vertex_cover` (b6326dc5, weak duality).

Reichmeider, *The Equivalence of Some Combinatorial Matching Theorems* (PhD thesis, Adelphi
University, 1978), Theorem 3-7 (p. 49), which reads König off the deficiency form of Hall; the
deficiency form is Theorem 3-3 and Corollary 3-4 (pp. 45–46), proved by adjoining new elements to
each set, as below. Let `X, Y` be a bipartition, and for `A ⊆ X` let `N(A) ⊆ Y` be its
neighbourhood. Pick `A ⊆ X` maximizing `|A| - |N(A)|`, and call the maximum `k`. It is at least 0,
since `A = ∅` gives 0.

* `C = (X \ A) ∪ N(A)` is a vertex cover with `|C| ≤ |X| - k`.
* Give every `x ∈ X` the `k` extra pool elements `Fin k`, besides its neighbours. Hall's condition
  now holds, so Hall gives distinct representatives `f : X → V ⊕ Fin k`. At most `k` of them land
  in the pool, and the rest form a matching `M` with `|M| ≥ |X| - k ≥ |C|`.
* Weak duality bounds every matching by `|C|` and every cover below by `|M|`. So `|M| = |C|`, `M`
  is maximum and `C` is minimum.
-/

open Finset MatousekLP.Integrality

namespace HallToKonig

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Weak duality in the vocabulary of the target. -/
theorem card_le (M : Finset (Sym2 V)) (C : Finset V) (hM : IsMatching G M)
    (hC : G.IsVertexCover (C : Set V)) :
    M.card ≤ C.card :=
  LefebvreLemmas.graph_matching_card_le_vertex_cover G hM.1
    (fun e he f hf v hve hvf =>
      card_le_one.1 (hM.2 v) e (by simp [he, hve]) f (by simp [hf, hvf]))
    (fun _ _ h => by simpa using hC h)

end HallToKonig

open HallToKonig in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBipartite G) :
    ∃ M : Finset (Sym2 V), IsMatching G M ∧
      (∀ M' : Finset (Sym2 V), IsMatching G M' → M'.card ≤ M.card) ∧
      ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧
        (∀ C' : Finset V, G.IsVertexCover (C' : Set V) → C.card ≤ C'.card) ∧
        M.card = C.card := by
  classical
  obtain ⟨X, Y, hXY, -, hcross⟩ := hG
  let N : Finset V → Finset V := fun A => Y.filter (fun v => ∃ u ∈ A, G.Adj u v)
  obtain ⟨A, hAX, hA⟩ := Finset.exists_max_image X.powerset
    (fun B => (B.card : ℤ) - (N B).card) ⟨∅, empty_mem_powerset _⟩
  rw [mem_powerset] at hAX
  have hk : (N A).card ≤ A.card := by
    have := hA ∅ (empty_mem_powerset _)
    have hN0 : N ∅ = ∅ := by ext; simp [N]
    simp only [hN0, card_empty, Nat.cast_zero, sub_zero] at this
    omega
  obtain ⟨k, hkdef⟩ : ∃ k, k = A.card - (N A).card := ⟨_, rfl⟩
  -- the cover
  let C := (X \ A) ∪ N A
  have hC : G.IsVertexCover (C : Set V) := by
    intro u v huv
    simp only [C, coe_union, Set.mem_union, mem_coe, mem_sdiff, N, mem_filter]
    rcases hcross u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · by_cases huA : u ∈ A
      · exact Or.inr (Or.inr ⟨hv, u, huA, huv⟩)
      · exact Or.inl (Or.inl ⟨hu, huA⟩)
    · by_cases hvA : v ∈ A
      · exact Or.inl (Or.inr ⟨hu, v, hvA, huv.symm⟩)
      · exact Or.inr (Or.inl ⟨hv, hvA⟩)
  have hCcard : C.card ≤ X.card - k := by
    have := card_union_le (X \ A) (N A)
    have := card_sdiff_add_card_eq_card hAX
    change (X \ A ∪ N A).card ≤ _
    omega
  -- Hall's condition, after adding `k` pool elements to every set
  let t : X → Finset (V ⊕ Fin k) := fun x => (N {x.1}).disjSum univ
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    let B := s.map (Function.Embedding.subtype _)
    have hsub : (N B).disjSum (univ : Finset (Fin k)) ⊆ s.biUnion t := by
      rintro (v | j) hx
      · simp only [inl_mem_disjSum, N, B, mem_filter, mem_map, Function.Embedding.subtype_apply]
          at hx
        obtain ⟨hv, -, ⟨x, hx, rfl⟩, huv⟩ := hx
        exact mem_biUnion.2 ⟨x, hx, by simp [t, N, hv, huv]⟩
      · exact mem_biUnion.2 ⟨x0, hx0, by simp [t]⟩
    have h1 := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at h1
    have h2 := hA B (mem_powerset.2 fun v hv => by
      obtain ⟨x, -, rfl⟩ := mem_map.1 hv; exact x.2)
    rw [card_map] at h2
    omega
  have hcond : HallReps.CDR.HallCondition (fun x => (t x : Set (V ⊕ Fin k))) := by
    intro s
    have : (⋃ i ∈ s, (t i : Set (V ⊕ Fin k))) = ↑(s.biUnion t) := by ext; simp
    rw [this, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hall s
  obtain ⟨f, hfinj, hft⟩ := HallReps.CDR.theorem1_hall _ hcond
  -- the representatives outside the pool give the matching
  let h : X → V := fun x => Sum.elim id (fun _ => x.1) (f x)
  let Q := univ.filter (fun x : X => (f x).isLeft = true)
  have hQ : ∀ x ∈ Q, f x = Sum.inl (h x) := by
    intro x hx
    simp only [Q, mem_filter, mem_univ, true_and] at hx
    rcases hfx : f x with v | j
    · simp [h, hfx]
    · simp [hfx] at hx
  have hadj : ∀ x ∈ Q, h x ∈ Y ∧ G.Adj x.1 (h x) := by
    intro x hx
    have := hft x
    rw [hQ x hx] at this
    simpa [t, N] using this
  have hQcard : X.card - k ≤ Q.card := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset X))
      (fun x => (f x).isLeft = true)
    have h2 : (univ.filter (fun x : X => ¬ (f x).isLeft = true)).card ≤ k := by
      have := card_le_card_of_injOn (s := univ.filter (fun x : X => ¬ (f x).isLeft = true))
        (t := (univ : Finset (Fin k)).map Function.Embedding.inr) f
        (fun x hx => by
          rcases hfx : f x with v | j
          · simp [hfx] at hx
          · simp)
        hfinj.injOn
      simpa using this
    rw [card_univ, Fintype.card_coe] at h1
    change Q.card + _ = _ at h1
    omega
  let M := Q.image (fun x => s(x.1, h x))
  have hM : IsMatching G M := by
    refine ⟨fun e he => ?_, fun v => card_le_one.2 fun e he e' he' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      exact (hadj x hx).2
    simp only [M, mem_filter, mem_image] at he he'
    obtain ⟨⟨x, hx, rfl⟩, hve⟩ := he
    obtain ⟨⟨x', hx', rfl⟩, hve'⟩ := he'
    have hXh : ∀ y ∈ Q, ∀ z : X, z.1 ≠ h y := fun y hy z hz =>
      disjoint_left.1 hXY z.2 (hz ▸ (hadj y hy).1)
    suffices x = x' by rw [this]
    rw [Sym2.mem_iff] at hve hve'
    rcases hve with rfl | rfl <;> rcases hve' with hv | hv
    · exact Subtype.ext hv
    · exact absurd hv (hXh x' hx' x)
    · exact absurd hv.symm (hXh x hx x')
    · exact hfinj (by rw [hQ x hx, hQ x' hx', hv])
  have hMcard : M.card = Q.card := card_image_of_injOn fun x _ x' hx' hxx => by
    rcases Sym2.eq_iff.1 hxx with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Subtype.ext h1
    · exact absurd (h1 ▸ (hadj x' hx').1) (disjoint_left.1 hXY x.2)
  have hMC : M.card = C.card := le_antisymm (card_le M C hM hC) (by omega)
  exact ⟨M, hM, fun M' hM' => hMC ▸ card_le M' C hM' hC, C, hC,
    fun C' hC' => hMC ▸ card_le M C' hM hC', hMC⟩

