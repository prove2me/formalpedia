-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.edmonds_disjoint_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:37:34.731295+00:00
-- url     : https://prove2.me/submissions/e5345807-00f7-45af-9f57-777777c58509

import Mathlib
import Theorems.hex_5a.hex_6e.Thm_DirectedGlobalMincut_Sampling_edmonds_weighted_packing

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace EDK

variable {n m : ℕ}

lemma tree_reach (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) (v : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r v := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have := A.reach v (by rw [hV]; exact Finset.mem_univ _)
  rw [hr, hA] at this; exact this

lemma tree_subset (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T ⊆ G.arcs := by
  obtain ⟨A, _, _, hA⟩ := hT; rw [← hA]; exact A.arcs_subset

lemma tree_enters (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) : 1 ≤ (T ∩ G.enteringArcs S).card := by
  obtain ⟨⟨v, hv⟩, hr⟩ := hS
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
      x ∈ S → ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd h hr
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨a, ha, h1, h2⟩ := hyz
      by_cases hy : y ∈ S
      · exact ih hy
      · exact ⟨a, ha, h1 ▸ hy, h2 ▸ hz⟩
  obtain ⟨a, ha, h1, h2⟩ := key v (tree_reach G r T hT v) hv
  apply Finset.card_pos.2
  refine ⟨a, Finset.mem_inter.2 ⟨ha, ?_⟩⟩
  simp only [Digraph.enteringArcs, Finset.mem_filter]
  exact ⟨tree_subset G r T hT ha, h1, h2⟩

end EDK

open EDK in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (k : ℕ) :
    (∃ A : Fin k → Finset (Fin m), (∀ s, IsTree G r (A s)) ∧
      ∀ s t, s ≠ t → Disjoint (A s) (A t)) ↔
    ∀ S, IsRootedCut r S → k ≤ (G.enteringArcs S).card := by
  constructor
  · rintro ⟨A, hA, hdis⟩ S hS
    have hsub : Finset.univ.biUnion (fun s => A s ∩ G.enteringArcs S) ⊆ G.enteringArcs S := by
      intro e he
      obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 he
      exact (Finset.mem_inter.1 hs).2
    have hcard : (Finset.univ.biUnion (fun s => A s ∩ G.enteringArcs S)).card =
        ∑ s, (A s ∩ G.enteringArcs S).card := by
      apply Finset.card_biUnion
      intro s _ t _ hst
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdis s t hst)
    have hge : k ≤ ∑ s : Fin k, (A s ∩ G.enteringArcs S).card := by
      calc k = ∑ _s : Fin k, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun s _ => tree_enters G r (A s) (hA s) S hS)
    calc k ≤ _ := hge
      _ = _ := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  · intro h
    let w : Fin m → ℕ := fun e => if e ∈ G.arcs then 1 else 0
    have hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e := by
      intro S hS
      have hw : ∑ e ∈ G.enteringArcs S, w e = (G.enteringArcs S).card := by
        rw [Finset.card_eq_sum_ones]
        apply Finset.sum_congr rfl; intro e he
        have : e ∈ G.arcs := (Finset.mem_filter.1 he).1
        simp [w, this]
      rw [hw]; exact h S hS
    obtain ⟨A, hA, hmult⟩ := edmonds_weighted_packing G r w k hcut
    refine ⟨A, hA, fun s t hst => Finset.disjoint_left.2 (fun e hs ht => ?_)⟩
    have h2 : 2 ≤ (Finset.univ.filter (fun u => e ∈ A u)).card := by
      have : ({s, t} : Finset (Fin k)) ⊆ Finset.univ.filter (fun u => e ∈ A u) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> simp [hs, ht]
      calc 2 = ({s, t} : Finset (Fin k)).card := (Finset.card_pair hst).symm
        _ ≤ _ := Finset.card_le_card this
    have := hmult e
    have hw1 : w e ≤ 1 := by simp only [w]; split_ifs <;> omega
    omega
