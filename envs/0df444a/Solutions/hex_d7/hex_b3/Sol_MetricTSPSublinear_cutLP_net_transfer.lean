-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_net_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:32:42.756767+00:00
-- url     : https://prove2.me/submissions/24d38b5b-da31-438e-b20e-97d4bdf09929

import Theorems.hex_85.hex_87.Thm_MetricTSPSublinear_cutLP_mono
import Theorems.hex_a2.hex_e4.Thm_MetricTSPSublinear_cutLP_refine_sandwich

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S T : Finset (Fin n)) (f g : Fin n → Fin n) (hf : ∀ v ∈ S, f v ∈ T) (hg : ∀ w ∈ T, g w ∈ S) :
    |cutLP d S - cutLP d T| ≤ max (∑ v ∈ S, d v (f v)) (∑ w ∈ T, d w (g w)) := by
  have h1 : cutLP d S ≤ cutLP d T + ∑ v ∈ S, d v (f v) :=
    (cutLP_mono d hd S (T ∪ S) Finset.subset_union_right).trans
      (cutLP_refine_sandwich d hd T S f hf).2
  have h2 : cutLP d T ≤ cutLP d S + ∑ w ∈ T, d w (g w) :=
    (cutLP_mono d hd T (S ∪ T) Finset.subset_union_right).trans
      (cutLP_refine_sandwich d hd S T g hg).2
  rw [abs_le]
  constructor
  · linarith [le_max_right (∑ v ∈ S, d v (f v)) (∑ w ∈ T, d w (g w))]
  · linarith [le_max_left (∑ v ∈ S, d v (f v)) (∑ w ∈ T, d w (g w))]
