-- Prove2me | solution 1 for Erdos1182.F_ge_pred
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:00:01.151565+00:00
-- url     : https://prove2.me/submissions/9ced3ba3-ee49-4ee6-ad73-532c857f60b0

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic
import Theorems.hex_f8.hex_b1.Thm_Erdos1182_greedy_isContained
import Theorems.hex_04.hex_6b.Thm_Erdos1182_dichotomy
import Theorems.hex_fd.hex_0b.Thm_Erdos1182_not_isContained_compl_bip
import Theorems.hex_bd.hex_a4.Thm_Erdos1182_tree_mem_ramseySet

section
open Finset

namespace Erdos1182

lemma graphRamsey_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphRamsey (⊤ : SimpleGraph (Fin 3)) G = sInf (RamseySet G) := rfl

/-- In `Cᶜ`, the non-neighbours of `x` other than `x` are the `C`-neighbours of `x`. -/
lemma compl_nonnbrs {W : Type*} [Fintype W] [DecidableEq W] (C : SimpleGraph W)
    [DecidableRel C.Adj] (x : W) :
    univ.filter (fun y => y ≠ x ∧ ¬ Cᶜ.Adj x y) = univ.filter (C.Adj x) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, SimpleGraph.compl_adj, not_and, not_not]
  constructor
  · rintro ⟨hne, h⟩; exact h (Ne.symm hne)
  · intro h; exact ⟨(C.ne_of_adj h).symm, fun _ => h⟩

lemma sq_mem_ramseySet {n : ℕ} (G : SimpleGraph (Fin n)) : n * n ∈ RamseySet G := by
  classical
  intro C
  rcases dichotomy C G with h | h | hdeg
  · exact Or.inl h
  · exact Or.inr h
  right
  apply greedy_isContained G Cᶜ (fun v => v.val) (n - 1) (n - 1)
  · intro u v huv h; exact G.ne_of_adj huv (Fin.ext h)
  · intro v
    calc (univ.filter (fun w => G.Adj v w ∧ w.val < v.val)).card ≤ (univ.erase v).card := by
          apply card_le_card
          intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          exact mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, mem_univ _⟩
      _ = n - 1 := by simp
  · intro x; rw [compl_nonnbrs]; exact hdeg x
  · simp only [Fintype.card_fin]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith

lemma ramseySet_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) : (RamseySet G).Nonempty :=
  ⟨_, sq_mem_ramseySet G⟩

lemma bip_triangleFree (n N : ℕ) : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained (bip n N) := by
  rintro ⟨g⟩
  have h01 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  have h02 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
  have h12 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
  simp only [bip] at h01 h02 h12
  have key : ∀ p q r : Prop, (p ≠ q) → (p ≠ r) → (q ≠ r) → False := by
    intro p q r h1 h2 h3
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all
  exact key _ _ _ h01 h02 h12

lemma not_mem_ramseySet {n N : ℕ} (hN : N ≤ 2 * n - 2) (G : SimpleGraph (Fin n))
    (hG : G.Connected) : N ∉ RamseySet G := fun h =>
  (h (bip n N)).elim (bip_triangleFree n N) (not_isContained_compl_bip hN G hG)

/-- `2n - 1 ≤ R(K₃, G)` for every connected `G` on `n` vertices. -/
theorem ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  rw [graphRamsey_eq]
  refine le_csInf (ramseySet_nonempty G) fun N hN => ?_
  by_contra h
  exact not_mem_ramseySet (by lia) G hG hN

section Tree

variable {V : Type*} {T : SimpleGraph V}

end Tree

/-- **Chvátal's theorem** for `K₃`: every tree is good. -/
theorem chvatal {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) : IsTriangleGood T :=
  le_antisymm (by rw [graphRamsey_eq]; exact Nat.sInf_le (tree_mem_ramseySet T hT))
    (ramsey_ge T hT.connected)

/-- A connected graph on `n` vertices with at most `n - 1` edges is a tree. -/
lemma isTree_of_ncard_le {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (he : G.edgeSet.ncard ≤ n - 1) : G.IsTree := by
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  have hn : 0 < n := Fintype.card_pos_iff.mpr hG.nonempty |>.trans_eq (Fintype.card_fin n)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h1
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  exact ⟨hG, by lia⟩

/-- If `q ≤ n.choose 2` and every connected graph on `n` vertices with at most `q` edges is good,
then `q ≤ F n`. -/
theorem le_F {n q : ℕ} (hq : q ≤ n.choose 2)
    (h : ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G) :
    q ≤ F n :=
  le_csSup ⟨n.choose 2, fun _ hp => hp.1⟩ ⟨hq, h⟩

end Erdos1182
end

open Finset
open Erdos1182
theorem solution {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ F n := by
  refine le_F ?_ fun G hG he => chvatal G (isTree_of_ncard_le G hG he)
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  rw [show m + 2 - 1 = m + 1 by lia]
  nlinarith
