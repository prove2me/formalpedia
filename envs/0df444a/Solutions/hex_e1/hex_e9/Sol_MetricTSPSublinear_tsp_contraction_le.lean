-- Prove2me | solution 1 for MetricTSPSublinear.tsp_contraction_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:46:16.824899+00:00
-- url     : https://prove2.me/submissions/65da22a8-e980-43ca-ab56-c1f49cfa5c61

import Theorems.hex_fa.hex_64.Thm_MetricTSPSublinear_tsp_le_closed_walk

open MetricTSPSublinear in
theorem solution {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (d' : Fin m → Fin m → ℝ)
    (hd' : DoublingMST.IsMetric d') (φ : Fin n → Fin m) (hφ : Function.Surjective φ)
    (hlip : ∀ u v, d' (φ u) (φ v) ≤ d u v) :
    MetricTSP.tspOpt d' ≤ MetricTSP.tspOpt d := by
  conv_rhs => unfold MetricTSP.tspOpt
  refine le_csInf ⟨_, Equiv.refl _, rfl⟩ ?_
  rintro t ⟨π, rfl⟩
  have hsurj : Function.Surjective (fun i => φ (π i)) := by
    intro u
    obtain ⟨v, rfl⟩ := hφ u
    exact ⟨π.symm v, by simp⟩
  refine (tsp_le_closed_walk hm d' hd' _ hsurj).trans ?_
  unfold MetricTSP.tourCost
  exact Finset.sum_le_sum (fun i _ => hlip _ _)
