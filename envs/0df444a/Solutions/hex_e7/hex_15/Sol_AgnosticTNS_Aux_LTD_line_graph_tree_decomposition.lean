-- Prove2me | solution 1 for AgnosticTNS.Aux.LTD.line_graph_tree_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:45:56.377745+00:00
-- url     : https://prove2.me/submissions/14880562-54c8-410c-b69a-a84c5724ae9a

import Mathlib

open Classical

namespace AgnosticTNS.Aux.LTDpf

theorem mem_edge_iff {V : Type} {u v w : V} : w ∈ s(u, v) ↔ w = u ∨ w = v := Sym2.mem_iff

end AgnosticTNS.Aux.LTDpf

open AgnosticTNS.Aux.LTDpf in
theorem solution {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph ι) (hT : T.IsTree)
    (B : ι → Finset V) (t Δ : ℕ)
    (hcov : ∀ v, ∃ i, v ∈ B i)
    (hedge : ∀ u v, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (hconn : ∀ v, (T.induce {i | v ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ t + 1)
    (hdeg : ∀ v, G.degree v ≤ Δ) :
    (∀ e ∈ G.edgeFinset, ∃ i, e ∈ (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e)) ∧
    (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
      ∃ i, e₁ ∈ (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e) ∧
        e₂ ∈ (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e)) ∧
    (∀ e ∈ G.edgeFinset,
      (T.induce {i | e ∈ (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e)}).Connected) ∧
    (∀ i, (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e).card ≤ Δ * (t + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      have hadj : G.Adj u v := by simpa using he
      obtain ⟨i, hu, -⟩ := hedge u v hadj
      exact ⟨i, Finset.mem_filter.2 ⟨he, u, hu, Sym2.mem_mk_left u v⟩⟩
  · intro e₁ he₁ e₂ he₂ ⟨v, hv1, hv2⟩
    obtain ⟨i, hi⟩ := hcov v
    exact ⟨i, Finset.mem_filter.2 ⟨he₁, v, hi, hv1⟩, Finset.mem_filter.2 ⟨he₂, v, hi, hv2⟩⟩
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      have hadj : G.Adj u v := by simpa using he
      have hset : {i | s(u, v) ∈ (G.edgeFinset.filter fun e => ∃ w ∈ B i, w ∈ e)} =
          {i | u ∈ B i} ∪ {i | v ∈ B i} := by
        ext i
        simp only [Finset.mem_filter, Set.mem_ofPred_eq, Set.mem_union, mem_edge_iff]
        constructor
        · rintro ⟨-, w, hw, rfl | rfl⟩
          · exact Or.inl hw
          · exact Or.inr hw
        · rintro (h | h)
          · exact ⟨he, u, h, Or.inl rfl⟩
          · exact ⟨he, v, h, Or.inr rfl⟩
      rw [hset]
      obtain ⟨i, hu, hv⟩ := hedge u v hadj
      exact SimpleGraph.induce_union_connected (hconn u).preconnected (hconn v).preconnected ⟨i, hu, hv⟩
  · intro i
    calc (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e).card
        ≤ ((B i).biUnion fun v => G.incidenceFinset v).card := by
          apply Finset.card_le_card
          intro e he
          obtain ⟨he, v, hv, hve⟩ := Finset.mem_filter.1 he
          refine Finset.mem_biUnion.2 ⟨v, hv, ?_⟩
          rw [SimpleGraph.mem_incidenceFinset]
          exact ⟨SimpleGraph.mem_edgeFinset.1 he, hve⟩
      _ ≤ ∑ v ∈ B i, (G.incidenceFinset v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ B i, Δ := by
          apply Finset.sum_le_sum
          intro v _
          rw [SimpleGraph.card_incidenceFinset_eq_degree]
          exact hdeg v
      _ = (B i).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (t + 1) * Δ := Nat.mul_le_mul_right _ (hwidth i)
      _ = Δ * (t + 1) := Nat.mul_comm _ _
