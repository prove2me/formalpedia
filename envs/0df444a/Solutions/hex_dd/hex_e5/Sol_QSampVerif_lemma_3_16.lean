-- Prove2me | solution 1 for QSampVerif.lemma_3_16
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T17:13:51.152437+00:00
-- url     : https://prove2.me/submissions/ee2a33a8-6e21-475c-bd3d-55b3f881a83d

import Definitions.hex_24.hex_fa.Def_QSampVerif_Multigraph

set_option autoImplicit false

open QSampVerif
open scoped BigOperators

-- A boundary edge either disagrees outside S or contributes to a degree in S.
private theorem singleton_boundary_le {V : Type*} [DecidableEq V]
    (S : Finset V) (s : V → Bool) (b : Bool) (A : Finset V)
    (hA : ∀ v, v ∈ A ↔ v ∉ S ∧ s v = b) (e : Sym2 V) :
    (⟨{e}⟩ : Multigraph V).boundary A ≤ (⟨{e}⟩ : Multigraph V).disagreements S s +
      ∑ v ∈ S, (⟨{e}⟩ : Multigraph V).degree v := by
  refine e.inductionOn fun u w => ?_
  by_cases hIncident : ∃ v ∈ S, v ∈ s(u, w)
  · obtain ⟨v, hv, hEdge⟩ := hIncident
    have hDegree : 1 ≤ (⟨{s(u, w)}⟩ : Multigraph V).degree v := by
      by_cases he : s(u, w) = s(v, v) <;> simp [Multigraph.degree, he, hEdge]
    have hDegreeSum := hDegree.trans (Finset.single_le_sum
      (fun t _ => Nat.zero_le ((⟨{s(u, w)}⟩ : Multigraph V).degree t)) hv)
    have hCut : (⟨{s(u, w)}⟩ : Multigraph V).boundary A ≤ 1 :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_singleton _)
    omega
  have hu : u ∉ S := fun hu => hIncident ⟨u, hu, Sym2.mem_mk_left u w⟩
  have hw : w ∉ S := fun hw => hIncident ⟨w, hw, Sym2.mem_mk_right u w⟩
  have hc (v : V) (hv : v ∉ S) : decide (v ∈ A) = decide (s v = b) := by
    simp [hA v, hv]
  have hCross : Multigraph.crosses A s(u, w) = (s u != s w) := by
    change (decide (u ∈ A) ^^ decide (w ∈ A)) = (s u != s w)
    rw [hc u hu, hc w hw]
    cases b <;> cases s u <;> cases s w <;> decide
  have hEq : (⟨{s(u, w)}⟩ : Multigraph V).boundary A =
      (⟨{s(u, w)}⟩ : Multigraph V).disagreements S s := by
    unfold Multigraph.boundary Multigraph.disagreements
    rw [Multiset.filter_singleton, Multiset.filter_singleton]
    simp [hCross, hu, hw]
  omega

private theorem boundary_le_disagreements {V : Type*} [DecidableEq V]
    (G : Multigraph V) (S : Finset V) (s : V → Bool) (b : Bool) (A : Finset V)
    (hA : ∀ v, v ∈ A ↔ v ∉ S ∧ s v = b) :
    G.boundary A ≤ G.disagreements S s + ∑ v ∈ S, G.degree v := by
  -- Add the single-edge bounds over the edge multiset to retain multiplicity.
  rcases G with ⟨edges⟩
  induction edges using Multiset.induction_on with
  | empty => simp [Multigraph.boundary, Multigraph.disagreements, Multigraph.degree]
  | cons e edges ih =>
    have he := singleton_boundary_le S s b A hA e
    simp only [Multigraph.boundary, Multigraph.disagreements, Multigraph.degree] at ih he ⊢
    rw [← Multiset.singleton_add]
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.map_add, Multiset.sum_add,
      Finset.sum_add_distrib]
    omega

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V) (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (α : ℝ) (_hα : 0 ≤ α) (hG : G.HasEdgeExpansion α)
    (S : Finset V) (s : V → Bool) :
    α * (min (Finset.univ.filter fun v => v ∉ S ∧ s v = false).card
        (Finset.univ.filter fun v => v ∉ S ∧ s v = true).card : ℕ) - (Δ : ℝ) * S.card ≤
      (G.disagreements S s : ℝ) := by
  let A (b : Bool) : Finset V := Finset.univ.filter fun v => v ∉ S ∧ s v = b
  change α * (min (A false).card (A true).card : ℕ) - (Δ : ℝ) * S.card ≤ _
  have hA (b : Bool) (v : V) : v ∈ A b ↔ v ∉ S ∧ s v = b := by simp [A]
  have hDisjoint : Disjoint (A false) (A true) := by
    refine Finset.disjoint_left.mpr fun v hv₀ hv₁ => ?_
    exact Bool.false_ne_true (((hA false v).mp hv₀).2.symm.trans ((hA true v).mp hv₁).2)
  have hCard := Finset.card_le_univ (A false ∪ A true)
  rw [Finset.card_union_of_disjoint hDisjoint] at hCard
  have hDegree : ∑ v ∈ S, G.degree v ≤ Δ * S.card := by
    calc
      ∑ v ∈ S, G.degree v ≤ ∑ _v ∈ S, Δ := Finset.sum_le_sum fun v _ => hΔ v
      _ = Δ * S.card := by simp [Nat.mul_comm]
  have bound (b : Bool) (hb : 2 * (A b).card ≤ Fintype.card V) :
      α * (A b).card - (Δ : ℝ) * S.card ≤ G.disagreements S s := by
    have hb' : (2 : ℝ) * ((A b).card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hb
    have hExp := hG (A b) (by linarith)
    have hCount := (boundary_le_disagreements G S s b (A b) (hA b)).trans
      (Nat.add_le_add_left hDegree _)
    have hCount' : (G.boundary (A b) : ℝ) ≤ (G.disagreements S s : ℝ) + (Δ : ℝ) * S.card := by
      exact_mod_cast hCount
    linarith
  rcases le_total (A false).card (A true).card with h | h
  · rw [min_eq_left h]
    exact bound false (by omega)
  · rw [min_eq_right h]
    exact bound true (by omega)
