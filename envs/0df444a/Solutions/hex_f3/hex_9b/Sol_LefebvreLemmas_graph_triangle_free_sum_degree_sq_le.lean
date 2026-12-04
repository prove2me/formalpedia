-- Prove2me | solution 1 for LefebvreLemmas.graph_triangle_free_sum_degree_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:39:50.79264+00:00
-- url     : https://prove2.me/submissions/c13f9d83-5451-4849-8fea-a617dac84f37

import Mathlib

set_option autoImplicit false

open Finset in
/-- Double counting: `∑_v ∑_{w ∼ v} f(w) = ∑_w deg(w) f(w)`. -/
private lemma sum_nbr_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) :
    ∑ v, ∑ w ∈ G.neighborFinset v, f w = ∑ w, G.degree w * f w := by
  calc ∑ v, ∑ w ∈ G.neighborFinset v, f w = ∑ v, ∑ w, if G.Adj v w then f w else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [G.neighborFinset_eq_filter, sum_filter]
    _ = ∑ w, ∑ v, if G.Adj v w then f w else 0 := sum_comm
    _ = ∑ w, ∑ v ∈ G.neighborFinset w, f w := by
        refine sum_congr rfl fun w _ => ?_
        rw [G.neighborFinset_eq_filter, sum_filter]
        refine sum_congr rfl fun v _ => ?_
        simp [G.adj_comm]
    _ = ∑ w, G.degree w * f w := by
        refine sum_congr rfl fun w _ => ?_
        rw [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]

open Finset in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    ∑ v, G.degree v ^ 2 ≤ Fintype.card V * G.edgeFinset.card := by
  set n := Fintype.card V
  set e := G.edgeFinset.card
  have hadj : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ n := by
    intro u v huv
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [disjoint_left]
      intro w hu hv
      exact hG {u, v, w} (SimpleGraph.is3Clique_triple_iff.2
        ⟨huv, (G.mem_neighborFinset u w).1 hu, (G.mem_neighborFinset v w).1 hv⟩)
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
      ← card_union_of_disjoint hdisj]
    exact card_le_univ _
  have hsum : ∑ v, G.degree v = 2 * e := G.sum_degrees_eq_twice_card_edges
  have h1 : ∑ v, ∑ w ∈ G.neighborFinset v, (G.degree v + G.degree w)
      ≤ ∑ v, ∑ w ∈ G.neighborFinset v, n :=
    sum_le_sum fun v _ => sum_le_sum fun w hw => hadj v w ((G.mem_neighborFinset v w).1 hw)
  have h2 : ∑ v, ∑ w ∈ G.neighborFinset v, (G.degree v + G.degree w)
      = 2 * ∑ v, G.degree v ^ 2 := by
    simp_rw [sum_add_distrib]
    rw [sum_nbr_sum G (fun w => G.degree w)]
    simp only [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
    simp_rw [sq]
    ring
  have h3 : ∑ v, ∑ w ∈ G.neighborFinset v, n = n * (2 * e) := by
    simp only [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
    rw [← sum_mul, hsum, mul_comm]
  rw [h2, h3] at h1
  nlinarith
