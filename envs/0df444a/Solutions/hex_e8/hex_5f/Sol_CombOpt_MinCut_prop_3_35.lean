-- Prove2me | solution 1 for CombOpt.MinCut.prop_3_35
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:11:14.199636+00:00
-- url     : https://prove2.me/submissions/3638c8f0-eb22-4f88-b6b5-8919d6b2738c

import Mathlib
import Definitions.hex_f3.hex_1e.Def_CombOpt_MinCut_CapGraph
import Definitions.hex_c7.hex_a3.Def_CombOpt_MinCut_CapGraph_delta
import Definitions.hex_73.hex_ef.Def_CombOpt_MinCut_Separates
import Definitions.hex_f2.hex_3d.Def_CombOpt_MinCut_CapGraph_identify

/-!
Informal proof. Let `f : V → V(G_vw)` send `v, w` to the new node `x = none` and every other node
`a` to `some a`, so the ends of an edge `e` of `G_vw` are `f` applied to the ends of `e` in `G`.
Key lemma: for every `S' ⊆ V(G_vw)`, `δ_G(f⁻¹ S')` is `δ_{G_vw}(S')` read in `E`. An edge of `G`
is in `δ_G(f⁻¹ S')` iff it has an end `a` with `f a ∈ S'` and an end `b` with `f b ∉ S'`. Such an
edge is not in `γ({v, w})`: if both ends were in `{v, w}`, then `f a = f b = x`. So it is an edge of
`G_vw`, and the condition is exactly membership in `δ_{G_vw}(S')`.
Part 1 takes `S = f⁻¹ S'`. Part 2: let `g x = v`, `g (some a) = a` and `S' = g⁻¹ S`. Then
`f⁻¹ S' = S`: for `a ∉ {v, w}`, `g (f a) = a`; for `a ∈ {v, w}`, `g (f a) = v` and `v ∈ S ↔ a ∈ S`
because `S` does not separate `v` from `w`. The key lemma gives the claim.
-/

open CombOpt.MinCut

open Classical in
theorem mincut_delta_preimage {V E : Type*} [Fintype V] [Fintype E] (G : CapGraph V E) (v w : V)
    (S' : Finset (Option {a : V // a ≠ v ∧ a ≠ w})) :
    G.delta (Finset.univ.filter fun a =>
        (if h : a ≠ v ∧ a ≠ w then some ⟨a, h⟩ else none) ∈ S') =
      ((G.identify v w).delta S').map (Function.Embedding.subtype _) := by
  ext e
  simp [CapGraph.delta, CapGraph.identify, Sym2.mem_map]
  intro x hx hxS y hy hyS
  by_contra hno
  push Not at hno
  have hx' : ¬ (x ≠ v ∧ x ≠ w) := fun h => h.2 (hno x hx h.1)
  have hy' : ¬ (y ≠ v ∧ y ≠ w) := fun h => h.2 (hno y hy h.1)
  simp only [ne_eq] at hx' hy'
  rw [dif_neg hx'] at hxS
  rw [dif_neg hy'] at hyS
  exact hyS hxS

open Classical in
theorem mincut_preimage_back {V : Type*} [Fintype V] (v w : V) (S : Finset V)
    (hS : ¬ Separates S v w) :
    (Finset.univ.filter fun a =>
        (if h : a ≠ v ∧ a ≠ w then some ⟨a, h⟩ else none) ∈
          (Finset.univ.filter fun x : Option {a : V // a ≠ v ∧ a ≠ w} => x.elim v (·.1) ∈ S)) =
      S := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : a ≠ v ∧ a ≠ w
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]
    simp only [Option.elim_none]
    simp only [Separates, xor_iff_not_iff, not_not] at hS
    simp only [ne_eq, not_and_or, not_not] at h
    rcases h with rfl | rfl
    · exact Iff.rfl
    · exact hS

open Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : CapGraph V E) (v w : V)
    (hvw : v ≠ w) :
    (∀ S' : Finset (Option {a : V // a ≠ v ∧ a ≠ w}), ∃ S : Finset V,
      G.delta S = ((G.identify v w).delta S').map (Function.Embedding.subtype _)) ∧
    (∀ S : Finset V, ¬ Separates S v w → ∃ S' : Finset (Option {a : V // a ≠ v ∧ a ≠ w}),
      ((G.identify v w).delta S').map (Function.Embedding.subtype _) = G.delta S) := by
  refine ⟨fun S' => ⟨_, mincut_delta_preimage G v w S'⟩, fun S hS =>
    ⟨Finset.univ.filter fun x : Option {a : V // a ≠ v ∧ a ≠ w} => x.elim v (·.1) ∈ S, ?_⟩⟩
  rw [← mincut_delta_preimage G v w, mincut_preimage_back v w S hS]
