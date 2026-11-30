-- Prove2me | solution 1 for MetricTSPSublinear.tsp_ge_mst_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:41.113549+00:00
-- url     : https://prove2.me/submissions/645f501e-8775-4c7b-8a26-439f607127ea

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_05.hex_27.Thm_MetricTSPSublinear_tour_ge_mst_add_edge
import Theorems.hex_bb.hex_ab.Thm_MetricTSPSublinear_opt_attained

open MetricTSPSublinear in
theorem solution {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (n : ℝ) * DoublingMST.mstWeight d ≤ ((n : ℝ) - 1) * MetricTSP.tspOpt d := by
  obtain ⟨⟨π, hπ⟩, -⟩ := opt_attained hn d
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    tour_ge_mst_add_edge hn d hd π i)
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hc : ∑ i, d (π i) (π (finRotate n i)) = MetricTSP.tourCost d π := rfl
  rw [hc, hπ] at h
  linarith
