-- Prove2me | solution 1 for MetricTSPSublinear.tsp_diam_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:42.158356+00:00
-- url     : https://prove2.me/submissions/8d197207-b1a0-42e9-8ccd-62b744769ceb

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Theorems.hex_ad.hex_1f.Thm_MetricTSPSublinear_closed_walk_lower_bound
import Theorems.hex_6a.hex_ae.Thm_MetricTSPSublinear_cutLP_pair_diam
import Theorems.hex_bb.hex_ab.Thm_MetricTSPSublinear_opt_attained

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ u v : Fin n, 2 * d u v ≤ MetricTSP.tspOpt d) ∧
    ∀ D : ℝ, (∀ u v : Fin n, d u v ≤ D) → MetricTSP.tspOpt d ≤ (n : ℝ) * D := by
  refine ⟨fun u v => ?_, fun D hD => ?_⟩
  · have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)
    obtain ⟨⟨π, hπ⟩, -⟩ := opt_attained hn d
    have h1 := closed_walk_lower_bound d hd n π π.surjective
    have h2 := (cutLP_pair_diam d hd).2 Finset.univ u (Finset.mem_univ _) v (Finset.mem_univ _)
    have hc : ∑ i, d (π i) (π (finRotate n i)) = MetricTSP.tourCost d π := rfl
    rw [hc, hπ] at h1
    have := le_max_right (DoublingMST.mstWeight d) (2 * cutLP d Finset.univ)
    linarith
  · have hbdd : BddBelow {t : ℝ | ∃ π : Equiv.Perm (Fin n), t = MetricTSP.tourCost d π} := by
      have : {t : ℝ | ∃ π : Equiv.Perm (Fin n), t = MetricTSP.tourCost d π} =
          Set.range (fun π => MetricTSP.tourCost d π) := by
        ext t; simp [eq_comm]
      rw [this]; exact (Set.finite_range _).bddBelow
    have hle : MetricTSP.tspOpt d ≤ MetricTSP.tourCost d 1 := csInf_le hbdd ⟨1, rfl⟩
    have hsum : MetricTSP.tourCost d 1 ≤ ∑ _i : Fin n, D := by
      unfold MetricTSP.tourCost
      exact Finset.sum_le_sum (fun i _ => hD _ _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
