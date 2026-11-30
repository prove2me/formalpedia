-- Prove2me | solution 1 for CombOpt.TJoin.eq_5_32
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:08:58.813541+00:00
-- url     : https://prove2.me/submissions/0605e50d-017d-43a1-a2b7-c1b93337e966

import Mathlib
import Definitions.hex_b7.hex_a1.Def_CombOpt_TJoin_Graph
import Definitions.hex_ed.hex_e1.Def_CombOpt_TJoin_Graph_cut
import Definitions.hex_08.hex_a2.Def_CombOpt_TJoin_Graph_IsTJoin
import Definitions.hex_46.hex_61.Def_CombOpt_TJoin_charVec

/-!
Informal proof. First the parity lemma `cutParity`: |J ∩ δ(S)| ≡ |S ∩ T| (mod 2). Mod 2, an
edge with ends a ≠ b lies in δ(v) for v ∈ S exactly [a ∈ S] + [b ∈ S] times, which is odd iff
the edge is in δ(S); loops are in no cut. Summing the T-join condition over v ∈ S and swapping
the sums gives the lemma. If |S ∩ T| is odd, |J ∩ δ(S)| is odd, hence at least 1, and
∑_{e ∈ δ(S)} χ^J(e) = |J ∩ δ(S)|.
-/

open CombOpt.TJoin

theorem cutParity_edge {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (z : Sym2 V) :
    (∑ v ∈ S, (if (∃ a ∈ ({v} : Finset V), a ∈ z) ∧ ∃ b ∈ ({v} : Finset V)ᶜ, b ∈ z
      then (1 : ZMod 2) else 0)) =
    if (∃ a ∈ S, a ∈ z) ∧ ∃ b ∈ Sᶜ, b ∈ z then 1 else 0 := by
  induction z using Sym2.ind with
  | _ a b =>
  have h1 : ∀ v, ((∃ x ∈ ({v} : Finset V), x ∈ s(a, b)) ∧ ∃ y ∈ ({v} : Finset V)ᶜ, y ∈ s(a, b))
      ↔ a ≠ b ∧ (v = a ∨ v = b) := by
    intro v
    simp only [Finset.mem_singleton, Finset.mem_compl, Sym2.mem_iff, exists_eq_left]
    constructor
    · rintro ⟨h, y, hy, rfl | rfl⟩ <;> rcases h with rfl | rfl <;> tauto
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨Or.inl rfl, b, fun h => hab h.symm, Or.inr rfl⟩
      · exact ⟨Or.inr rfl, a, fun h => hab h, Or.inl rfl⟩
  simp_rw [h1]
  by_cases hab : a = b
  · subst hab
    simp only [ne_eq, not_true_eq_false, false_and, if_false, Finset.sum_const_zero,
      Finset.mem_compl, Sym2.mem_iff, or_self, exists_eq_right]
    by_cases ha : a ∈ S <;> simp [ha]
  · have h2 : ∀ v, (if a ≠ b ∧ (v = a ∨ v = b) then (1 : ZMod 2) else 0) =
        (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
      intro v
      by_cases hva : v = a <;> by_cases hvb : v = b <;> subst_vars <;> simp_all [eq_comm]
    have h3 : ((∃ x ∈ S, x ∈ s(a, b)) ∧ ∃ y ∈ Sᶜ, y ∈ s(a, b)) ↔
        ((a ∈ S ∨ b ∈ S) ∧ (a ∉ S ∨ b ∉ S)) := by
      simp only [Finset.mem_compl, Sym2.mem_iff]
      constructor
      · rintro ⟨⟨x, hx, rfl | rfl⟩, y, hy, rfl | rfl⟩ <;> tauto
      · rintro ⟨h4 | h4, h5 | h5⟩
        exacts [⟨⟨a, h4, Or.inl rfl⟩, a, h5, Or.inl rfl⟩, ⟨⟨a, h4, Or.inl rfl⟩, b, h5, Or.inr rfl⟩,
          ⟨⟨b, h4, Or.inr rfl⟩, a, h5, Or.inl rfl⟩, ⟨⟨b, h4, Or.inr rfl⟩, b, h5, Or.inr rfl⟩]
    simp_rw [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, h3]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha, hb] <;> decide

theorem cutParity_card {α : Type*} [DecidableEq α] (A X : Finset α) :
    ((A ∩ X).card : ZMod 2) = ∑ x ∈ A, if x ∈ X then (1 : ZMod 2) else 0 := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

theorem cutParity {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : CombOpt.TJoin.Graph V E) (T : Finset V) (hT : Even T.card) (J : Finset E)
    (hJ : G.IsTJoin T J) (S : Finset V) :
    (J ∩ G.cut S).card ≡ (S ∩ T).card [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have hv : ∀ v, ((J ∩ G.cut {v}).card : ZMod 2) = ((T ∩ {v}).card : ZMod 2) :=
    fun v => (ZMod.natCast_eq_natCast_iff _ _ _).2 (hJ v)
  have hL : ((J ∩ G.cut S).card : ZMod 2) = ∑ v ∈ S, ((J ∩ G.cut {v}).card : ZMod 2) := by
    rw [cutParity_card, Finset.sum_congr rfl (fun v _ => cutParity_card J (G.cut {v})), Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [CombOpt.TJoin.Graph.cut, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (cutParity_edge S (G.ends e)).symm
  have hR : ((S ∩ T).card : ZMod 2) = ∑ v ∈ S, ((T ∩ {v}).card : ZMod 2) := by
    rw [cutParity_card]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : v ∈ T
    · simp [h, Finset.inter_singleton_of_mem h]
    · simp [h, Finset.inter_singleton_of_notMem h]
  rw [hL, hR]
  exact Finset.sum_congr rfl fun v _ => hv v

theorem charVec_sum {E : Type*} [DecidableEq E] (J X : Finset E) :
    ∑ e ∈ X, charVec J e = ((X ∩ J).card : ℝ) := by
  unfold charVec
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

theorem solution {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : CombOpt.TJoin.Graph V E) (T : Finset V) (hT : Even T.card) (J : Finset E) (hJ : G.IsTJoin T J)
    (S : Finset V) (hS : Odd (S ∩ T).card) :
    1 ≤ ∑ e ∈ G.cut S, charVec J e := by
  have hp := cutParity G T hT J hJ S
  unfold Nat.ModEq at hp
  rw [Nat.odd_iff] at hS
  have hpos : 0 < (G.cut S ∩ J).card := by
    rw [Finset.inter_comm]
    omega
  rw [charVec_sum]
  exact_mod_cast hpos
