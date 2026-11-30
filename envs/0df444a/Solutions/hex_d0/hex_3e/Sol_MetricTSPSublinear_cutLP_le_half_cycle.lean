-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_le_half_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:19:28.053445+00:00
-- url     : https://prove2.me/submissions/09f256a1-ea83-4aaf-afb3-0a87379f9693

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (k : ℕ) (f : Fin k → Fin n)
    (hS : ∀ v, v ∈ S ↔ ∃ i, f i = v) :
    cutLP d S ≤ (1 / 2) * ∑ i, d (f i) (f (finRotate k i)) := by
  have hdn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hc : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ u v => exact le_min (hdn u v) (hdn v u)
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hbdd : BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
      t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e} := by
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (hx.1 e))
  set g : Fin k → Sym2 (Fin n) := fun i => s(f i, f (finRotate k i)) with hg
  set x : Sym2 (Fin n) → ℝ := fun e => (1 / 2) * ∑ i, (if g i = e then (1 : ℝ) else 0) with hx
  have hxnn : ∀ e, 0 ≤ x e := fun e =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num))
  have hsumx : ∀ C : Finset (Sym2 (Fin n)), ∑ e ∈ C, x e =
      (1 / 2) * ∑ i, (if g i ∈ C then (1 : ℝ) else 0) := by
    intro C
    simp only [hx]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_ite_eq]
  have hfeas : IsCutFeasible S x := by
    refine ⟨hxnn, fun A hAS hAne hAne' => ?_⟩
    set P : Fin k → Prop := fun i => f i ∈ A with hP
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hbS, hbA⟩ : ∃ b ∈ S, b ∉ A := by
      by_contra h; push Not at h
      exact hAne' (Finset.Subset.antisymm hAS h)
    obtain ⟨ia, hia⟩ := (hS a).mp (hAS ha)
    obtain ⟨ib, hib⟩ := (hS b).mp hbS
    have hPa : P ia := by simp only [hP]; rw [hia]; exact ha
    have hPb : ¬ P ib := by simp only [hP]; rw [hib]; exact hbA
    have hne : ia ≠ ib := by rintro rfl; exact hPb hPa
    have hk : 2 ≤ k := by
      have h1 := ia.isLt
      have h2 := ib.isLt
      have h3 : ia.val ≠ ib.val := fun h => hne (Fin.ext h)
      omega
    have hcyc := isCycle_finRotate_of_le hk
    have hfix : ∀ y, finRotate k y ≠ y := fun y =>
      Equiv.Perm.mem_support.mp (by rw [support_finRotate_of_le hk]; exact Finset.mem_univ y)
    -- invariance under rotation would propagate to all indices
    have hprop : ∀ (Q : Fin k → Prop) (ia ib : Fin k), Q ia → ¬ Q ib →
        ∃ i, Q i ∧ ¬ Q (finRotate k i) := by
      intro Q ia ib hQa hQb
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht⟩ := hcyc.exists_pow_eq (hfix ia) (hfix ib)
      have : ∀ t : ℕ, Q (((finRotate k) ^ t) ia) := by
        intro t
        induction t with
        | zero => simpa using hQa
        | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hcon _ ih
      exact hQb (ht ▸ this t)
    obtain ⟨i1, h1, h1'⟩ := hprop P ia ib hPa hPb
    obtain ⟨i2, h2, h2'⟩ := hprop (fun i => ¬ P i) ib ia hPb (by simpa using hPa)
    simp only [not_not] at h2'
    have hi12 : i1 ≠ i2 := by rintro rfl; exact h2 h1
    have hmem1 : g i1 ∈ cutEdges S A := by
      unfold cutEdges
      refine Finset.mem_image.mpr ⟨(f i1, f (finRotate k i1)), Finset.mem_product.mpr
        ⟨h1, Finset.mem_sdiff.mpr ⟨(hS _).mpr ⟨_, rfl⟩, h1'⟩⟩, rfl⟩
    have hmem2 : g i2 ∈ cutEdges S A := by
      unfold cutEdges
      refine Finset.mem_image.mpr ⟨(f (finRotate k i2), f i2), Finset.mem_product.mpr
        ⟨h2', Finset.mem_sdiff.mpr ⟨(hS _).mpr ⟨_, rfl⟩, h2⟩⟩, Sym2.eq_swap⟩
    rw [hsumx]
    have : (2 : ℝ) ≤ ∑ i, (if g i ∈ cutEdges S A then (1 : ℝ) else 0) := by
      calc (2 : ℝ) = ∑ i ∈ ({i1, i2} : Finset (Fin k)),
            (if g i ∈ cutEdges S A then (1 : ℝ) else 0) := by
            rw [Finset.sum_pair hi12, if_pos hmem1, if_pos hmem2]; norm_num
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => by split_ifs <;> norm_num)
    linarith
  refine le_trans (csInf_le hbdd ⟨x, hfeas, rfl⟩) ?_
  have hterm : ∀ e, DoublingMST.edgeCost d e * x e =
      ∑ i, (1 / 2) * (if g i = e then DoublingMST.edgeCost d e else 0) := by
    intro e
    simp only [hx]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun e _ => hterm e), Finset.sum_comm]
  calc ∑ i, ∑ e ∈ pairsIn S, (1 / 2) * (if g i = e then DoublingMST.edgeCost d e else 0)
      = ∑ i, (1 / 2) * (if g i ∈ pairsIn S then DoublingMST.edgeCost d (g i) else 0) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.mul_sum, Finset.sum_ite_eq]
    _ ≤ ∑ i, (1 / 2) * DoublingMST.edgeCost d (g i) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        split_ifs
        · exact le_refl _
        · rw [mul_zero]; exact mul_nonneg (by norm_num) (hc _)
    _ = (1 / 2) * ∑ i, d (f i) (f (finRotate k i)) := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => hcmk _ _)
