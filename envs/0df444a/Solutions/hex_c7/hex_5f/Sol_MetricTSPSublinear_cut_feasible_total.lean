-- Prove2me | solution 1 for MetricTSPSublinear.cut_feasible_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:17.729132+00:00
-- url     : https://prove2.me/submissions/2073c0ab-d04c-44c5-ae5f-05559ea73db5

import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (x : Sym2 (Fin n) → ℝ) (hx : IsCutFeasible S x) :
    (S.card : ℝ) / 2 ≤ ∑ e ∈ pairsIn S, x e := by
  classical
  have h1 : ∀ v ∈ S, (1 : ℝ) ≤ ∑ e ∈ (pairsIn S).filter (fun e => v ∈ e), x e := by
    intro v hv
    have hsub : ({v} : Finset (Fin n)) ⊆ S := Finset.singleton_subset_iff.mpr hv
    have hne : ({v} : Finset (Fin n)) ≠ S := by
      intro h; rw [← h] at hS; simp at hS
    have hc := hx.2 {v} hsub (Finset.singleton_nonempty v) hne
    refine hc.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hx.1 e))
    intro e he
    unfold cutEdges at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff] at hab
    obtain ⟨rfl, hbS, hbv⟩ := hab
    simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
      Sym2.mem_iff]
    exact ⟨⟨⟨hv, hbS⟩, fun h => hbv (h ▸ rfl)⟩, by simp⟩
  have h2 : (S.card : ℝ) ≤ ∑ v ∈ S, ∑ e ∈ (pairsIn S).filter (fun e => v ∈ e), x e := by
    have : (S.card : ℝ) = ∑ v ∈ S, (1 : ℝ) := by simp
    rw [this]
    exact Finset.sum_le_sum h1
  have h3 : ∑ v ∈ S, ∑ e ∈ (pairsIn S).filter (fun e => v ∈ e), x e =
      ∑ e ∈ pairsIn S, ∑ v ∈ S, (if v ∈ e then x e else 0) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  have h4 : ∀ e ∈ pairsIn S, ∑ v ∈ S, (if v ∈ e then x e else 0) ≤ 2 * x e := by
    intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.filter (fun v => v ∈ e)).card ≤ 2 := by
      induction e with
      | _ a b =>
        calc (S.filter (fun v => v ∈ s(a, b))).card ≤ ({a, b} : Finset (Fin n)).card := by
              apply Finset.card_le_card
              intro v hv
              simp only [Finset.mem_filter, Sym2.mem_iff] at hv
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact hv.2
          _ ≤ 2 := Finset.card_le_two
    have : ((S.filter (fun v => v ∈ e)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right this (hx.1 e)
  have h5 := Finset.sum_le_sum h4
  rw [← Finset.mul_sum] at h5
  linarith
