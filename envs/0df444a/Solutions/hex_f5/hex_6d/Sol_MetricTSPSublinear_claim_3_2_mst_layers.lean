-- Prove2me | solution 1 for MetricTSPSublinear.claim_3_2_mst_layers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:32:04.726502+00:00
-- url     : https://prove2.me/submissions/203f1dc2-17fd-433d-8cfa-833e806e7472

import Mathlib
import Theorems.hex_2f.hex_63.Thm_AppliedComb_GraphAlg_spanning_forest_edges
import Theorems.hex_e9.hex_39.Thm_MetricTSPSublinear_mst_threshold_components

open SimpleGraph Finset

namespace MTSPLY
open scoped Classical


theorem heavy_count {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree)
    (hmin : ∀ T' : SimpleGraph (Fin (m + 1)), T'.IsTree → ∑ e ∈ T.edgeFinset, w e ≤ ∑ e ∈ T'.edgeFinset, w e)
    (t : ℝ) :
    (T.edgeFinset.filter (fun e => t ≤ w e)).card + 1 =
      Nat.card (fromEdgeSet {e : Sym2 (Fin (m + 1)) | w e < t}).ConnectedComponent := by
  set L := fromEdgeSet {e | e ∈ T.edgeSet ∧ w e < t} with hL
  set G := fromEdgeSet {e : Sym2 (Fin (m + 1)) | w e < t} with hG
  have hLT : L ≤ T := by
    intro u v h; simp only [hL, fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet] at h; exact h.1.1
  have hLacyc : L.IsAcyclic := hT.isAcyclic.anti hLT
  have hLG : L ≤ G := by
    intro u v h
    simp only [hL, hG, fromEdgeSet_adj, Set.mem_ofPred_eq] at h ⊢
    exact ⟨h.1.2, h.2⟩
  have hcomp : Nat.card L.ConnectedComponent = Nat.card G.ConnectedComponent := by
    apply Nat.card_congr
    refine Equiv.ofBijective (ConnectedComponent.map (Hom.ofLE hLG)) ⟨?_, ?_⟩
    · intro c d hcd
      induction c using ConnectedComponent.ind with | h u => ?_
      induction d using ConnectedComponent.ind with | h v => ?_
      rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk, ConnectedComponent.eq] at hcd
      rw [ConnectedComponent.eq]
      exact (MetricTSPSublinear.mst_threshold_components w T hT hmin).2 t u v hcd
    · intro c
      induction c using ConnectedComponent.ind with | h v => exact ⟨L.connectedComponentMk v, rfl⟩
  have hF := AppliedComb.GraphAlg.spanning_forest_edges L L (m + 1) (by simp) (by omega) ⟨le_rfl, hLacyc⟩
  have hLe : Nat.card L.edgeSet + Nat.card L.ConnectedComponent = m + 1 := by
    have h1 := hF.1
    have := hF.2.1 (m + 1 - Nat.card L.edgeSet) (by omega)
    rw [this]; omega
  have hLfin : Nat.card L.edgeSet = (T.edgeFinset.filter (fun e => w e < t)).card := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
    congr 1
    ext e
    simp only [mem_edgeFinset, mem_filter, hL, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, T.not_isDiag_of_mem_edgeSet h1⟩
  have hTc := hT.card_edgeFinset
  simp only [Fintype.card_fin] at hTc
  have hsplit := card_filter_add_card_filter_not (s := T.edgeFinset) (fun e => w e < t)
  have hneg : (T.edgeFinset.filter (fun e => ¬ w e < t)) = T.edgeFinset.filter (fun e => t ≤ w e) := by
    apply filter_congr; intro e _; exact not_lt
  rw [hneg] at hsplit
  rw [← hcomp]
  omega

end MTSPLY

open scoped Classical in
theorem solution {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) (T : SimpleGraph (Fin (m + 1)))
    (hT : T.IsTree)
    (hmin : ∀ T' : SimpleGraph (Fin (m + 1)), T'.IsTree → ∑ e ∈ T.edgeFinset, w e ≤ ∑ e ∈ T'.edgeFinset, w e)
    (N : ℕ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (hmono : StrictMono t) (k : Sym2 (Fin (m + 1)) → ℕ)
    (hk : ∀ e, k e ≤ N) (hwk : ∀ e, w e = t (k e)) :
    ∑ e ∈ T.edgeFinset, w e = ∑ i ∈ Finset.range N, (t (i + 1) - t i) *
      ((Nat.card (SimpleGraph.fromEdgeSet {e : Sym2 (Fin (m + 1)) | w e < t (i + 1)}).ConnectedComponent : ℝ) - 1) := by
  have htel : ∀ e, t (k e) = ∑ i ∈ range N, if i + 1 ≤ k e then t (i + 1) - t i else 0 := by
    intro e
    rw [← sum_filter]
    have hf : (range N).filter (fun i => i + 1 ≤ k e) = range (k e) := by
      ext i; simp only [mem_filter, mem_range]; constructor
      · rintro ⟨-, h⟩; omega
      · intro h; exact ⟨by have := hk e; omega, by omega⟩
    rw [hf, sum_range_sub (fun i => t i), ht0, sub_zero]
  have hcnt : ∀ i ∈ range N, (T.edgeFinset.filter (fun e => i + 1 ≤ k e)).card =
      (T.edgeFinset.filter (fun e => t (i + 1) ≤ w e)).card := by
    intro i _
    congr 1; apply filter_congr; intro e _
    rw [hwk e, hmono.le_iff_le]
  calc ∑ e ∈ T.edgeFinset, w e
      = ∑ e ∈ T.edgeFinset, ∑ i ∈ range N, (if i + 1 ≤ k e then t (i + 1) - t i else 0) := by
        apply sum_congr rfl; intro e _; rw [hwk e, htel e]
    _ = ∑ i ∈ range N, ∑ e ∈ T.edgeFinset, (if i + 1 ≤ k e then t (i + 1) - t i else 0) := sum_comm
    _ = ∑ i ∈ range N, (t (i + 1) - t i) * ((T.edgeFinset.filter (fun e => i + 1 ≤ k e)).card : ℝ) := by
        apply sum_congr rfl; intro i _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
        apply sum_congr rfl; intro i hi
        rw [hcnt i hi]
        have h := MTSPLY.heavy_count w T hT hmin (t (i + 1))
        have h' : ((T.edgeFinset.filter (fun e => t (i + 1) ≤ w e)).card : ℝ) + 1 =
            (Nat.card (fromEdgeSet {e : Sym2 (Fin (m + 1)) | w e < t (i + 1)}).ConnectedComponent : ℝ) := by
          exact_mod_cast h
        rw [← h']; ring
