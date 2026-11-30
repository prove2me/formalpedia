-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_lipschitz_image
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:47:44.498472+00:00
-- url     : https://prove2.me/submissions/e3b95252-4c74-46b5-acc1-de81bc463819

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (φ : Fin n → Fin n) (hφ : ∀ u ∈ S, ∀ v ∈ S, d (φ u) (φ v) ≤ d u v) :
    cutLP d (S.image φ) ≤ cutLP d S := by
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
  have hne : ∀ W : Finset (Fin n), ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e}).Nonempty := by
    intro W
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ W, b ∉ A := by
      by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
    have hmem : s(a, b) ∈ cutEdges W A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  have hbdd : ∀ W : Finset (Fin n), BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e} := by
    intro W
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (hx.1 e))
  set S' := S.image φ with hS'
  set P := pairsIn S with hP
  refine le_csInf (hne S) ?_
  rintro t ⟨x, hx, rfl⟩
  -- pushforward
  let x' : Sym2 (Fin n) → ℝ := fun e' => ∑ e ∈ P.filter (fun e => e.map φ = e'), x e
  have hx'0 : ∀ e', 0 ≤ x' e' := fun e' => Finset.sum_nonneg (fun e _ => hx.1 e)
  have hfib : ∀ C : Finset (Sym2 (Fin n)), ∑ e' ∈ C, x' e' =
      ∑ e ∈ P.filter (fun e => e.map φ ∈ C), x e := by
    intro C
    rw [Finset.sum_filter]
    simp only [x', Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_ite_eq]
  have hfeas : IsCutFeasible S' x' := by
    refine ⟨hx'0, fun A' hA' hA'ne hA'S => ?_⟩
    set A := S.filter (fun v => φ v ∈ A') with hA
    have hAS : A ⊆ S := Finset.filter_subset _ _
    have hAne : A.Nonempty := by
      obtain ⟨a', ha'⟩ := hA'ne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hA' ha')
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha'⟩⟩
    obtain ⟨b', hb'S, hb'A⟩ : ∃ b' ∈ S', b' ∉ A' := by
      by_contra h; push Not at h; exact hA'S (Finset.Subset.antisymm hA' h)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'S
    have hAS' : A ≠ S := by
      intro h
      have : b ∈ A := h ▸ hb
      exact hb'A (Finset.mem_filter.mp this).2
    have hcut := hx.2 A hAS hAne hAS'
    refine hcut.trans ?_
    rw [hfib]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hx.1 e)
    intro e he
    unfold cutEdges at he
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_sdiff, hA, Finset.mem_filter] at hpq
    obtain ⟨⟨hpS, hpA⟩, hqS, hqA⟩ := hpq
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [hP, pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
      exact ⟨⟨hpS, hqS⟩, fun h => hqA ⟨hqS, h ▸ hpA⟩⟩
    · rw [Sym2.map_mk]
      unfold cutEdges
      refine Finset.mem_image.mpr ⟨(φ p, φ q), Finset.mem_product.mpr ⟨hpA, ?_⟩, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem φ hqS, fun h => hqA ⟨hqS, h⟩⟩
  refine (csInf_le (hbdd S') ⟨x', hfeas, rfl⟩).trans ?_
  -- cost comparison
  have hcost : ∑ e' ∈ pairsIn S', DoublingMST.edgeCost d e' * x' e' =
      ∑ e ∈ P.filter (fun e => e.map φ ∈ pairsIn S'), DoublingMST.edgeCost d (e.map φ) * x e := by
    simp only [x', Finset.mul_sum]
    rw [Finset.sum_filter]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_ite_eq]
  rw [hcost]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans ?_
  · exact fun e _ _ => mul_nonneg (hc _) (hx.1 e)
  · refine Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_right ?_ (hx.1 e))
    induction e with
    | _ u v =>
      simp only [hP, pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff] at he
      rw [Sym2.map_mk, hcmk, hcmk]
      exact hφ u he.1.1 v he.1.2
