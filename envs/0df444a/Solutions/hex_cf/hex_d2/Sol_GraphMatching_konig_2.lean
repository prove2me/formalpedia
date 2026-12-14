-- Prove2me | solution 2 for GraphMatching.konig
-- status  : ACCEPTED   (prove)
-- author  : @Noah Amsel
-- created : 2026-12-14T03:41:22.940234+00:00
-- url     : https://prove2.me/submissions/61656896-9c2e-40f1-b5f7-eb1aafef7a0c

import Mathlib
import Theorems.hex_d6.hex_91.Thm_MatousekLP_Integrality_konig
import Definitions.hex_de.hex_56.Def_GraphMatching_basic

/-!
# Bridge: König's theorem (Matoušek–Gärtner form) ⇒ König's theorem (GraphMatching form)

Target: `GraphMatching.konig` (cfd2c5d0). Source: `MatousekLP.Integrality.konig` (d6915922).

A translation between two formalizations of the same theorem. The graph `H` on `Bool × V` is
bipartite with classes `false` and `true`. The source then gives a matching `M` of maximum size
and a vertex cover `C` of minimum size with `|M| = |C|`. The two notions of matching agree (at
most one matched edge per vertex, against pairwise disjoint edges), and so do the two notions
of vertex cover. So `matchingNumber H = |M|` (a sup that `M` attains) and `vcNumber H = |C|`
(a `Nat.find` that `C` attains). No weak duality is needed, since both optimality statements
are part of the source.
-/

open Finset

namespace MatousekKonigToKonig

variable {W : Type*} [DecidableEq W] {H : SimpleGraph W}

theorem isMatching_of (M : Finset (Sym2 W)) (h : GraphMatching.IsMatching H M) :
    MatousekLP.Integrality.IsMatching H M := by
  refine ⟨h.1, fun v => card_le_one.2 fun e he f hf => ?_⟩
  rw [mem_filter] at he hf
  by_contra hne
  exact h.2 e he.1 f hf.1 hne v he.2 hf.2

theorem isMatching_to (M : Finset (Sym2 W)) (h : MatousekLP.Integrality.IsMatching H M) :
    GraphMatching.IsMatching H M := by
  refine ⟨h.1, fun e he f hf hne x hxe hxf => hne ?_⟩
  exact card_le_one.1 (h.2 x) e (mem_filter.2 ⟨he, hxe⟩) f (mem_filter.2 ⟨hf, hxf⟩)

omit [DecidableEq W] in
theorem isVC_iff (C : Finset W) : GraphMatching.IsVC H C ↔ H.IsVertexCover (C : Set W) :=
  ⟨fun h _ _ hvw => by simpa using h _ _ hvw, fun h _ _ hvw => by simpa using h hvw⟩

end MatousekKonigToKonig

open MatousekKonigToKonig in
theorem solution {V : Type*} [Fintype V] (H : SimpleGraph (Bool × V))
    (hH : ∀ a u b v, H.Adj (a, u) (b, v) → a ≠ b) :
    GraphMatching.vcNumber H = GraphMatching.matchingNumber H := by
  classical
  have hbip : MatousekLP.Integrality.IsBipartite H := by
    refine ⟨univ.filter (·.1 = false), univ.filter (·.1 = true), ?_, ?_, ?_⟩
    · exact disjoint_filter.2 fun p _ h1 h2 => by simp [h1] at h2
    · ext p; cases p.1 <;> simp
    · rintro ⟨a, u⟩ ⟨b, v⟩ h
      have hab := hH a u b v h
      cases a <;> cases b <;> simp_all
  obtain ⟨M, hM, hMmax, C, hC, hCmin, hMC⟩ := MatousekLP.Integrality.konig H hbip
  have hm : GraphMatching.matchingNumber H = M.card := by
    unfold GraphMatching.matchingNumber
    exact le_antisymm (Finset.sup_le fun M' hM' => hMmax M' (isMatching_of M' (mem_filter.1 hM').2))
      (le_sup (f := card) (mem_filter.2 ⟨mem_univ _, isMatching_to M hM⟩))
  have hv : GraphMatching.vcNumber H = C.card := by
    unfold GraphMatching.vcNumber
    refine le_antisymm (Nat.find_min' _ ⟨C, (isVC_iff C).2 hC, rfl⟩) ?_
    obtain ⟨C', hC', hC'c⟩ := Nat.find_spec
      (⟨_, univ, GraphMatching.isVC_univ H, rfl⟩ : ∃ n, ∃ C : Finset (Bool × V),
        GraphMatching.IsVC H C ∧ C.card = n)
    exact hC'c ▸ hCmin C' ((isVC_iff C').1 hC')
  rw [hm, hv, hMC]
