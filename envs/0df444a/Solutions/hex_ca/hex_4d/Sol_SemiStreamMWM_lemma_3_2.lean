-- Prove2me | solution 1 for SemiStreamMWM.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:44:32.246147+00:00
-- url     : https://prove2.me/submissions/8ec54782-0f4f-4e23-9262-169a207bf393

import Mathlib
import Definitions.hex_a8.hex_1e.Def_SemiStreamMWM_Graph
import Definitions.hex_17.hex_49.Def_SemiStreamMWM_CutPartition

open Classical

namespace SemiStreamMWM.Lemma32

variable {V : Type}

lemma edge_sub (A B : Finset V) (e : Sym2 V) (c : ℝ) (hc : 0 ≤ c) :
    (if Crosses (A ∩ B) e then c else 0) + (if Crosses (A ∪ B) e then c else 0) ≤
      (if Crosses A e then c else 0) + (if Crosses B e then c else 0) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Crosses, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Finset.mem_inter,
      Finset.mem_union]
    by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> by_cases hc' : b ∈ A <;>
      by_cases hd : b ∈ B <;> simp [ha, hb, hc', hd, hc]

lemma edge_posi (A B : Finset V) (e : Sym2 V) (c : ℝ) (hc : 0 ≤ c) :
    (if Crosses (A \ B) e then c else 0) + (if Crosses (B \ A) e then c else 0) ≤
      (if Crosses A e then c else 0) + (if Crosses B e then c else 0) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Crosses, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Finset.mem_sdiff]
    by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> by_cases hc' : b ∈ A <;>
      by_cases hd : b ∈ B <;> simp [ha, hb, hc', hd, hc]


variable [Fintype V]

lemma xt_nonneg (G : SimpleGraph V) (δ : ℝ) (x : G.edgeSet → ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ truncPolytope G δ) (e : G.edgeSet) :
    0 ≤ xt G δ x e ∧ xt G δ x e ≤ x e := by
  have hg : 0 < gam δ := by
    unfold gam
    apply div_pos (by linarith)
    exact_mod_cast Nat.ceil_pos.mpr (by positivity)
  have hxe := hx.1 e
  unfold xt
  constructor
  · exact mul_nonneg hg.le (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hxe hg.le))
  · calc gam δ * (⌊x e / gam δ⌋ : ℝ) ≤ gam δ * (x e / gam δ) :=
          mul_le_mul_of_nonneg_left (Int.floor_le _) hg.le
      _ = x e := by field_simp

lemma root_nonneg (G : SimpleGraph V) (δ : ℝ) (x : G.edgeSet → ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ truncPolytope G δ) (v : V) : 0 ≤ 1 - δ - deg G (xt G δ x) v := by
  have h1 : deg G (xt G δ x) v ≤ deg G x v := by
    unfold deg
    apply Finset.sum_le_sum
    intro e _
    split_ifs
    · exact (xt_nonneg G δ x hδ0 hδ1 hx e).2
    · exact le_refl _
  have h2 := hx.2.1 v
  linarith

lemma cut_sub (G : SimpleGraph V) (δ : ℝ) (x : G.edgeSet → ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ truncPolytope G δ) (A B : Finset V) :
    cutCap G δ x (A ∩ B) + cutCap G δ x (A ∪ B) ≤ cutCap G δ x A + cutCap G δ x B := by
  unfold cutCap
  have he : (∑ e : G.edgeSet, if Crosses (A ∩ B) (e : Sym2 V) then xt G δ x e else 0) +
      (∑ e : G.edgeSet, if Crosses (A ∪ B) (e : Sym2 V) then xt G δ x e else 0) ≤
      (∑ e : G.edgeSet, if Crosses A (e : Sym2 V) then xt G δ x e else 0) +
      (∑ e : G.edgeSet, if Crosses B (e : Sym2 V) then xt G δ x e else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ =>
      edge_sub A B e _ (xt_nonneg G δ x hδ0 hδ1 hx e).1
  have hv := Finset.sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun v => 1 - δ - deg G (xt G δ x) v)
  linarith


lemma cut_posi (G : SimpleGraph V) (δ : ℝ) (x : G.edgeSet → ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ truncPolytope G δ) (A B : Finset V) :
    cutCap G δ x (A \ B) + cutCap G δ x (B \ A) ≤ cutCap G δ x A + cutCap G δ x B := by
  unfold cutCap
  have he : (∑ e : G.edgeSet, if Crosses (A \ B) (e : Sym2 V) then xt G δ x e else 0) +
      (∑ e : G.edgeSet, if Crosses (B \ A) (e : Sym2 V) then xt G δ x e else 0) ≤
      (∑ e : G.edgeSet, if Crosses A (e : Sym2 V) then xt G δ x e else 0) +
      (∑ e : G.edgeSet, if Crosses B (e : Sym2 V) then xt G δ x e else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ =>
      edge_posi A B e _ (xt_nonneg G δ x hδ0 hδ1 hx e).1
  have h1 := Finset.sum_inter_add_sum_sdiff A B (fun v => 1 - δ - deg G (xt G δ x) v)
  have h2 := Finset.sum_inter_add_sum_sdiff B A (fun v => 1 - δ - deg G (xt G δ x) v)
  rw [Finset.inter_comm] at h2
  have h3 : 0 ≤ ∑ v ∈ A ∩ B, (1 - δ - deg G (xt G δ x) v) :=
    Finset.sum_nonneg fun v _ => root_nonneg G δ x hδ0 hδ1 hx v
  linarith

lemma nest (G : SimpleGraph V) (δ : ℝ) (x : G.edgeSet → ℝ) (Qf : V → Finset V) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hx : x ∈ truncPolytope G δ) (hQ : ∀ v, IsMinimalMinCutSide G δ x v (Qf v))
    (u v : V) (h : u ∈ Qf v) : Qf u ⊆ Qf v := by
  obtain ⟨⟨huA, hA⟩, hminA⟩ := hQ u
  obtain ⟨⟨hvB, hB⟩, -⟩ := hQ v
  have hs := cut_sub G δ x hδ0 hδ1 hx (Qf u) (Qf v)
  have h1 := hA (Qf u ∩ Qf v) (Finset.mem_inter.mpr ⟨huA, h⟩)
  have h2 := hB (Qf u ∪ Qf v) (Finset.mem_union_right _ hvB)
  have hmin : IsMinCutSide G δ x u (Qf u ∩ Qf v) :=
    ⟨Finset.mem_inter.mpr ⟨huA, h⟩, fun S' hS' => by have := hA S' hS'; linarith⟩
  by_contra hne
  refine hminA _ ?_ (Finset.mem_inter.mpr ⟨huA, h⟩) hmin
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => hne ?_⟩
  rw [← heq]; exact Finset.inter_subset_right

end SemiStreamMWM.Lemma32

open SemiStreamMWM in
theorem solution {V : Type} [Fintype V] (G : SimpleGraph V) (δ : ℝ) (x : G.edgeSet → ℝ)
    (Qf : V → Finset V) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : x ∈ truncPolytope G δ)
    (hQ : ∀ v, IsMinimalMinCutSide G δ x v (Qf v)) :
    ∀ u v, Qf u ⊆ Qf v ∨ Qf v ⊆ Qf u ∨ Disjoint (Qf u) (Qf v) := by
  intro u v
  by_cases h1 : u ∈ Qf v
  · exact Or.inl (Lemma32.nest G δ x Qf hδ0 hδ1 hx hQ u v h1)
  by_cases h2 : v ∈ Qf u
  · exact Or.inr (Or.inl (Lemma32.nest G δ x Qf hδ0 hδ1 hx hQ v u h2))
  right; right
  obtain ⟨⟨huA, hA⟩, hminA⟩ := hQ u
  obtain ⟨⟨hvB, hB⟩, -⟩ := hQ v
  have hp := Lemma32.cut_posi G δ x hδ0 hδ1 hx (Qf u) (Qf v)
  have hu' : u ∈ Qf u \ Qf v := Finset.mem_sdiff.mpr ⟨huA, h1⟩
  have hv' : v ∈ Qf v \ Qf u := Finset.mem_sdiff.mpr ⟨hvB, h2⟩
  have e1 := hA _ hu'
  have e2 := hB _ hv'
  have hmin : IsMinCutSide G δ x u (Qf u \ Qf v) :=
    ⟨hu', fun S' hS' => by have := hA S' hS'; linarith⟩
  by_contra hnd
  refine hminA _ ?_ hu' hmin
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => hnd ?_⟩
  exact Finset.sdiff_eq_self_iff_disjoint.mp heq
