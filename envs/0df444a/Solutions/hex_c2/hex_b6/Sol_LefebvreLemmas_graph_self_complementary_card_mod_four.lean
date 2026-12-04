-- Prove2me | solution 1 for LefebvreLemmas.graph_self_complementary_card_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:11:19.893694+00:00
-- url     : https://prove2.me/submissions/043c52f0-50af-4b42-b4ec-dc80c495e8cb

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G ≃g Gᶜ) :
    Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1 := by
  classical
  have he : G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
    classical
    have hd : Disjoint G.edgeFinset Gᶜ.edgeFinset := SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
    have he : (G ⊔ Gᶜ).edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      SimpleGraph.edgeFinset_inj.mpr sup_compl_eq_top
    rw [← Finset.card_union_of_disjoint hd, ← SimpleGraph.edgeFinset_sup, he,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  rw [← e.card_edgeFinset_eq, Nat.choose_two_right] at he
  generalize Fintype.card V = n at he ⊢
  let q := n / 4
  have hh : n = 4 * q + n % 4 := by dsimp [q]; omega
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with ha | ha | ha | ha
  · exact Or.inl ha
  · exact Or.inr ha
  · rw [ha] at hh
    rw [hh] at he
    have hb : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    rw [hb] at he
    ring_nf at he
    omega
  · rw [ha] at hh
    rw [hh] at he
    have hb : 4 * q + 3 - 1 = 4 * q + 2 := by omega
    rw [hb] at he
    ring_nf at he
    omega
