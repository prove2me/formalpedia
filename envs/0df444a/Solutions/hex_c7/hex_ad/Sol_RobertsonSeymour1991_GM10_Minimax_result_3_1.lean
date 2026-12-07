-- Prove2me | solution 1 for RobertsonSeymour1991.GM10.Minimax.result_3_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:12:35.442104+00:00
-- url     : https://prove2.me/submissions/aac44610-d574-434f-a15d-efaf9e1901ee

import Mathlib
import Definitions.hex_9b.hex_3e.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.hex_b8.hex_4a.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.hex_b3.hex_1a.Def_RobertsonSeymour1991_GM10_Minimax_Bias

set_option autoImplicit false

namespace RobertsonSeymour1991.GM10.Minimax

open Classical

lemma rs31_main {E : Type} [Finite E] (κ : Set E → ℤ)
    (𝒜 : Set (Set E)) (ℬ : Set (Set E)) (hB : IsBias κ ℬ) (hAB : 𝒜 ⊆ ℬ) (n : ℕ)
    (L : TreeLabelling κ 𝒜 n) : False := by
  obtain ⟨_, hB1, hB2⟩ := hB
  have hcomp : ∀ u w, L.T.Adj u w → (L.α u w ∈ ℬ ↔ L.α w u ∉ ℬ) := by
    intro u w h
    have hc := L.compl u w h
    constructor
    · intro h1 h2
      apply hB2 _ h1 _ h2 _ h1
      rw [hc]; simp
    · intro h2
      rcases hB1 _ (L.efficient u w h) with h1 | h1
      · exact h1
      · exfalso; apply h2; rw [hc, compl_compl] at h1; exact h1
  -- out-edges
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => L.T.Adj p.1 p.2 ∧ L.α p.1 p.2 ∉ ℬ)
  have hS : S.card = L.T.edgeFinset.card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simpa using hp.1
    · intro p hp p' hp' he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have := (hcomp _ _ hp.1).not_left.1 hp.2
        rw [h1, h2] at this
        exact hp'.2 this
    · intro e he
      induction e using Sym2.ind with
      | h u w =>
        have hadj : L.T.Adj u w := by simpa using he
        by_cases h : L.α u w ∈ ℬ
        · refine ⟨(w, u), ?_, Sym2.eq_swap⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hadj.symm, (hcomp u w hadj).1 h⟩
        · exact ⟨(u, w), by simp [S, hadj, h], rfl⟩
  have hcard := L.ternary.1.card_edgeFinset
  simp only [Fintype.card_fin] at hcard
  obtain ⟨t, ht⟩ : ∃ t, ∀ w, L.T.Adj t w → L.α t w ∈ ℬ := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ S.image Prod.fst := by
      intro u _
      obtain ⟨w, hw, hw'⟩ := hcon u
      exact Finset.mem_image.2 ⟨(u, w), by simp [S, hw, hw'], rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := S) (f := Prod.fst)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rcases L.ternary.2 t with h1 | h3
  · obtain ⟨w, hw⟩ := Set.ncard_eq_one.1 h1
    have hadj : L.T.Adj t w := by
      have : w ∈ L.T.neighborSet t := by rw [hw]; rfl
      exact this
    rcases L.leaf t w hadj h1 with hu | ⟨X, hX, hXu⟩
    · apply hB2 _ (ht w hadj) _ (ht w hadj) _ (ht w hadj); rw [hu]; simp
    · apply hB2 _ (ht w hadj) _ (hAB hX) _ (hAB hX); rw [Set.union_assoc, Set.union_self, hXu]
  · obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Set.ncard_eq_three.1 h3
    have hm : ∀ v, v ∈ ({x, y, z} : Set (Fin n)) → L.T.Adj t v := by
      intro v hv; rw [← hs] at hv; exact hv
    have ax := hm x (by simp)
    have ay := hm y (by simp)
    have az := hm z (by simp)
    exact hB2 _ (ht x ax) _ (ht y ay) _ (ht z az) (L.node t x y z ax ay az hxy hxz hyz)

end RobertsonSeymour1991.GM10.Minimax

open RobertsonSeymour1991.GM10.Minimax in
theorem solution {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
    (𝒜 : Set (Set E)) (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0) :
    (∃ ℬ : Set (Set E), IsBias κ ℬ ∧ 𝒜 ⊆ ℬ) → ¬ ∃ n : ℕ, Nonempty (TreeLabelling κ 𝒜 n) := by
  rintro ⟨ℬ, hB, hAB⟩ ⟨n, ⟨L⟩⟩
  exact rs31_main κ 𝒜 ℬ hB hAB n L

#print axioms solution
