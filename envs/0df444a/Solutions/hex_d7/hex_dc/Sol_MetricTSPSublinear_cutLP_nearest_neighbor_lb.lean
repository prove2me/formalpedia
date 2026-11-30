-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_nearest_neighbor_lb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:42:18.859305+00:00
-- url     : https://prove2.me/submissions/6533efd4-0bf5-449d-8298-52f74f429813

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (f : Fin n → Fin n) (hfS : ∀ v ∈ S, f v ∈ S) (hfne : ∀ v ∈ S, f v ≠ v)
    (hmin : ∀ v ∈ S, ∀ u ∈ S, u ≠ v → d v (f v) ≤ d v u) :
    (1 / 2 : ℝ) * ∑ v ∈ S, d v (f v) ≤ cutLP d S := by
  classical
  have hdn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hc : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ u v => rw [hcmk]; exact hdn u v
  have hne : ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
      t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e}).Nonempty := by
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ S, b ∉ A := by
      by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
    have hmem : s(a, b) ∈ cutEdges S A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  refine le_csInf hne ?_
  rintro t ⟨x, hx, rfl⟩
  set y : Sym2 (Fin n) → ℝ := fun e => DoublingMST.edgeCost d e * x e with hy
  have hy0 : ∀ e, 0 ≤ y e := fun e => mul_nonneg (hc e) (hx.1 e)
  have h1 : ∀ v ∈ S, d v (f v) ≤ ∑ e ∈ (pairsIn S).filter (fun e => v ∈ e), y e := by
    intro v hv
    have hsub : ({v} : Finset (Fin n)) ⊆ S := Finset.singleton_subset_iff.mpr hv
    have hneS : ({v} : Finset (Fin n)) ≠ S := by
      intro h
      have := hfS v hv
      rw [← h, Finset.mem_singleton] at this
      exact hfne v hv this
    have hcut := hx.2 {v} hsub (Finset.singleton_nonempty v) hneS
    have hcsub : cutEdges S {v} ⊆ (pairsIn S).filter (fun e => v ∈ e) := by
      intro e he
      unfold cutEdges at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff] at hab
      obtain ⟨rfl, hbS, hbv⟩ := hab
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
        Sym2.mem_iff]
      exact ⟨⟨⟨hv, hbS⟩, fun h => hbv (h ▸ rfl)⟩, by simp⟩
    have hge : ∀ e ∈ cutEdges S {v}, d v (f v) * x e ≤ y e := by
      intro e he
      unfold cutEdges at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff] at hab
      obtain ⟨rfl, hbS, hbv⟩ := hab
      simp only [hy]
      rw [hcmk]
      exact mul_le_mul_of_nonneg_right (hmin a hv b hbS (fun h => hbv (h ▸ rfl))) (hx.1 _)
    calc d v (f v) = d v (f v) * 1 := (mul_one _).symm
      _ ≤ d v (f v) * ∑ e ∈ cutEdges S {v}, x e := mul_le_mul_of_nonneg_left hcut (hdn _ _)
      _ = ∑ e ∈ cutEdges S {v}, d v (f v) * x e := Finset.mul_sum _ _ _
      _ ≤ ∑ e ∈ cutEdges S {v}, y e := Finset.sum_le_sum hge
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcsub (fun e _ _ => hy0 e)
  have h2 : ∑ v ∈ S, d v (f v) ≤ ∑ v ∈ S, ∑ e ∈ (pairsIn S).filter (fun e => v ∈ e), y e :=
    Finset.sum_le_sum h1
  have h3 : ∑ v ∈ S, ∑ e ∈ (pairsIn S).filter (fun e => v ∈ e), y e =
      ∑ e ∈ pairsIn S, ∑ v ∈ S, (if v ∈ e then y e else 0) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  have h4 : ∀ e ∈ pairsIn S, ∑ v ∈ S, (if v ∈ e then y e else 0) ≤ 2 * y e := by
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
    exact mul_le_mul_of_nonneg_right this (hy0 e)
  have h5 := Finset.sum_le_sum h4
  rw [← Finset.mul_sum] at h5
  show (1 / 2 : ℝ) * ∑ v ∈ S, d v (f v) ≤ ∑ e ∈ pairsIn S, y e
  linarith
