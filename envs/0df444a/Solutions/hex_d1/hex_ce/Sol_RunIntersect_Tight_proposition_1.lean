-- Prove2me | solution 1 for RunIntersect.Tight.proposition_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:15:34.110649+00:00
-- url     : https://prove2.me/submissions/87bd8b4e-227e-46c6-9f6c-64da7055f488
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_6f.hex_83.Def_RunIntersect_Tight_Setting
import Theorems.hex_b5.hex_5b.Thm_RunIntersect_Tight_ri_binary_ineq
import Theorems.hex_68.hex_6a.Thm_RunIntersect_Tight_ri_components_ge
set_option autoImplicit false
open RunIntersect.Tight

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (G : RunIntersect.Tight.Hypergraph α) :
    ∀ d : RunIntersect.Tight.RIData G, ∀ z ∈ RunIntersect.Tight.MP G, d.lhs z ≤ d.rhs := by
  intro d z hz
  have hconv : Convex ℝ {z : α ⊕ Finset α → ℝ | d.lhs z ≤ d.rhs} := by
    intro y hy w hw a b ha hb hab
    have key : d.lhs (a • y + b • w) = a * d.lhs y + b * d.lhs w := by
      simp only [RIData.lhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    show d.lhs (a • y + b • w) ≤ d.rhs
    rw [key]
    have h1 : a * d.lhs y ≤ a * d.rhs := mul_le_mul_of_nonneg_left hy ha
    have h2 : b * d.lhs w ≤ b * d.rhs := mul_le_mul_of_nonneg_left hw hb
    have h3 : a * d.rhs + b * d.rhs = d.rhs := by rw [← add_mul, hab, one_mul]
    linarith
  refine convexHull_min ?_ hconv hz
  intro z hz
  obtain ⟨hbin, hprod, -⟩ := hz
  show d.lhs z ≤ d.rhs
  have hmemfold : ∀ (L : List (Finset α)) (v : α),
      v ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ L, v ∈ A := by
    intro L v
    induction L with
    | nil => simp
    | cons a L ih => simp [ih]
  have hidxget : ∀ i < d.ord.length, d.ord.idxOf (d.ord.getD i ∅) = i := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact List.Nodup.idxOf_getElem d.hnodup i hi
  have reidx : ∀ f : Finset α → ℝ,
      ∑ k ∈ d.K, f k = ∑ i ∈ Finset.range d.ord.length, f (d.ord.getD i ∅) := by
    intro f
    rw [← d.hord]
    apply Finset.sum_nbij' (fun k => d.ord.idxOf k) (fun i => d.ord.getD i ∅)
    · intro k hk
      simp only [List.mem_toFinset] at hk
      simpa using List.idxOf_lt_length_iff.2 hk
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      simp only [Finset.mem_coe, List.mem_toFinset]
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    · intro k hk
      simp only [Finset.mem_coe, List.mem_toFinset] at hk
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hk)]
      exact List.getElem_idxOf _
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      exact hidxget i hi
    · intro k hk
      simp only [Finset.mem_coe, List.mem_toFinset] at hk
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hk), List.getElem_idxOf]
  set l : List (Finset α) := d.ord.map (d.e0 ∩ ·) with hl
  have hlen : l.length = d.ord.length := by simp [hl]
  have hlget : ∀ i < d.ord.length, l.getD i ∅ = d.e0 ∩ d.ord.getD i ∅ := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
    simp [hl]
  have hKV : ∀ k ∈ d.K, k ⊆ G.V := fun k hk =>
    G.edge_subset k (Finset.mem_erase.1 (d.hK hk)).2
  have he0V : d.e0 ⊆ G.V := G.edge_subset _ d.he0
  have hordK : ∀ i < d.ord.length, d.ord.getD i ∅ ∈ d.K := by
    intro i hi
    rw [← d.hord, List.getD_eq_getElem _ _ hi]
    simpa using List.getElem_mem hi
  have hsub : ∀ A ∈ l, A ⊆ d.e0 := by
    intro A hA
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hA
    exact Finset.inter_subset_left
  have hne : ∀ A ∈ l, A.Nonempty := by
    intro A hA
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hA
    exact d.hadj k (by rw [← d.hord]; simpa using hk)
  have hNidx : ∀ i < d.ord.length, d.N (d.ord.getD i ∅) = Nset l i := by
    intro i hi
    simp only [RIData.N, hidxget i hi]
    rfl
  have hu' : ∀ k < l.length, (Nset l k).Nonempty → d.u (d.ord.getD k ∅) ∈ Nset l k := by
    intro k hk hne'
    rw [hlen] at hk
    have := d.hu _ (hordK k hk)
    rw [hidxget k hk] at this
    exact this hne'
  have hbin' : ∀ v ∈ d.e0, z (Sum.inl v) = 0 ∨ z (Sum.inl v) = 1 := fun v hv => hbin v (he0V hv)
  have hmain := ri_binary_ineq d.e0 l hsub hne d.hri (fun k => d.u (d.ord.getD k ∅)) hu'
    (fun v => z (Sum.inl v)) hbin'
  have hcomp := ri_components_ge d.e0 l hsub hne d.hri
  have hms : (l : Multiset (Finset α)) = d.K.val.map (d.e0 ∩ ·) := by
    rw [← d.hord, List.toFinset_val, List.dedup_eq_self.2 d.hnodup, hl]
    simp
  rw [hms] at hcomp
  -- pieces
  have hS1 : ∑ k ∈ d.K.filter (fun k => (d.N k).Nonempty), z (Sum.inl (d.u k)) =
      ∑ k ∈ (Finset.range l.length).filter (fun k => (Nset l k).Nonempty),
        z (Sum.inl (d.u (d.ord.getD k ∅))) := by
    rw [Finset.sum_filter, Finset.sum_filter, reidx (fun k => if (d.N k).Nonempty then
      z (Sum.inl (d.u k)) else 0), hlen]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [hNidx i hi]
  have hU : d.e0 \ d.K.biUnion id = d.e0 \ prefixUnion l l.length := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, id, prefixUnion, List.take_length,
      hmemfold, hl, List.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro ⟨A, ⟨k, hk, rfl⟩, hv⟩
      exact h2 ⟨k, by rw [← d.hord]; simpa using hk, (Finset.mem_inter.1 hv).2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro ⟨k, hk, hv⟩
      exact h2 ⟨d.e0 ∩ k, ⟨k, by rw [← d.hord] at hk; simpa using hk, rfl⟩,
        Finset.mem_inter.2 ⟨h1, hv⟩⟩
  have hS3 : ∑ k ∈ d.K, z (Sum.inr k) ≤
      ∑ k ∈ Finset.range l.length, ∏ v ∈ l.getD k ∅, z (Sum.inl v) := by
    rw [reidx (fun k => z (Sum.inr k)), hlen]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hlget i hi]
    have hk := hordK i hi
    rw [hprod _ (Finset.mem_erase.1 (d.hK hk)).2]
    set k := d.ord.getD i ∅
    rw [← Finset.prod_inter_mul_prod_diff k d.e0 (fun v => z (Sum.inl v)), Finset.inter_comm]
    have hnn : ∀ s : Finset α, s ⊆ G.V → 0 ≤ ∏ v ∈ s, z (Sum.inl v) := by
      intro s hs
      apply Finset.prod_nonneg
      intro v hv
      rcases hbin v (hs hv) with h | h <;> rw [h] <;> norm_num
    have hle1 : ∏ v ∈ k \ d.e0, z (Sum.inl v) ≤ 1 := by
      apply Finset.prod_le_one
      · intro v hv
        rcases hbin v (hKV k hk (Finset.mem_sdiff.1 hv).1) with h | h <;> rw [h] <;> norm_num
      · intro v hv
        rcases hbin v (hKV k hk (Finset.mem_sdiff.1 hv).1) with h | h <;> rw [h] <;> norm_num
    have h0 := hnn (d.e0 ∩ k) (fun v hv => he0V (Finset.mem_inter.1 hv).1)
    nlinarith
  have hrhs : (((Finset.range l.length).filter (fun k => Nset l k = ∅)).card : ℝ) +
      ((d.e0 \ prefixUnion l l.length).card : ℝ) - 1 ≤ d.rhs := by
    have : (((Finset.range l.length).filter (fun k => Nset l k = ∅)).card : ℝ) +
      ((d.e0 \ prefixUnion l l.length).card : ℝ) ≤
        (numComponents d.e0 (d.K.val.map (d.e0 ∩ ·)) : ℝ) := by exact_mod_cast hcomp
    unfold RIData.rhs
    linarith
  have hlhs : d.lhs z = -(∑ k ∈ (Finset.range l.length).filter (fun k => (Nset l k).Nonempty),
        z (Sum.inl (d.u (d.ord.getD k ∅)))) +
      (∑ v ∈ d.e0 \ prefixUnion l l.length, z (Sum.inl v)) +
      (∑ k ∈ d.K, z (Sum.inr k)) - ∏ v ∈ d.e0, z (Sum.inl v) := by
    unfold RIData.lhs
    rw [hS1, hU, hprod _ d.he0]
  rw [hlhs]
  linarith
