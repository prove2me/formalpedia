-- Prove2me | solution 1 for LefebvreLemmas.graph_tree_leaf_count
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:39:48.854744+00:00
-- url     : https://prove2.me/submissions/3796fd66-746b-46bc-a716-eb526a0a43c1

import Mathlib

set_option autoImplicit false

open Finset in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    ((Finset.univ.filter (fun v => G.degree v = 1)).card : ℤ)
        = 2 + ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ G.degree v), ((G.degree v : ℤ) - 2) ∧
      ∀ v, G.degree v ≤ (Finset.univ.filter (fun v => G.degree v = 1)).card := by
  have hE : #G.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
  have hsum : ∑ v, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hpos : ∀ v, 1 ≤ G.degree v := fun v =>
    (hT.connected.preconnected.minDegree_pos_of_nontrivial).trans_le (G.minDegree_le_degree v)
  have hZ : ∑ v, ((G.degree v : ℤ) - 2) = -2 := by
    rw [sum_sub_distrib, ← Nat.cast_sum, hsum, sum_const, card_univ, nsmul_eq_mul]
    have : ((#G.edgeFinset : ℕ) : ℤ) + 1 = (Fintype.card V : ℤ) := by exact_mod_cast hE
    push_cast
    linarith
  have hsplit := sum_filter_add_sum_filter_not univ (fun v => G.degree v = 1)
    (fun v => ((G.degree v : ℤ) - 2))
  have hleaf : ∑ v ∈ univ.filter (fun v => G.degree v = 1), ((G.degree v : ℤ) - 2)
      = -((univ.filter (fun v => G.degree v = 1)).card : ℤ) := by
    rw [sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun v hv => by
      rw [mem_filter] at hv
      rw [hv.2]
      norm_num), sum_const]
    simp
  have hfil : univ.filter (fun v => ¬ G.degree v = 1) = univ.filter (fun v => 2 ≤ G.degree v) :=
    filter_congr (fun v _ => by have := hpos v; omega)
  rw [hfil, hleaf, hZ] at hsplit
  have hid : ((univ.filter (fun v => G.degree v = 1)).card : ℤ)
      = 2 + ∑ v ∈ univ.filter (fun v => 2 ≤ G.degree v), ((G.degree v : ℤ) - 2) := by linarith
  refine ⟨hid, fun v => ?_⟩
  have hnn : ∀ w ∈ univ.filter (fun v => 2 ≤ G.degree v), (0 : ℤ) ≤ (G.degree w : ℤ) - 2 := by
    intro w hw
    rw [mem_filter] at hw
    have : (2 : ℤ) ≤ G.degree w := by exact_mod_cast hw.2
    linarith
  have h0 := sum_nonneg hnn
  have : (G.degree v : ℤ) ≤ (univ.filter (fun v => G.degree v = 1)).card := by
    by_cases hv : 2 ≤ G.degree v
    · have := single_le_sum hnn (mem_filter.2 ⟨mem_univ v, hv⟩)
      linarith
    · have : (G.degree v : ℤ) ≤ 1 := by exact_mod_cast (by omega : G.degree v ≤ 1)
      linarith
  exact_mod_cast this
