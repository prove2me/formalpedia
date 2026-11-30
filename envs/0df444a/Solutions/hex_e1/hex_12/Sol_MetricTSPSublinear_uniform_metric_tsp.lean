-- Prove2me | solution 1 for MetricTSPSublinear.uniform_metric_tsp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:44:55.852858+00:00
-- url     : https://prove2.me/submissions/c17859e0-c09b-4742-8f79-ac77754a781f

import Theorems.hex_4f.hex_cc.Thm_MetricTSPSublinear_uniform_metric_tight
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3

open MetricTSPSublinear in
theorem solution {n : ℕ} (hn : 2 ≤ n) :
    MetricTSP.tspOpt (fun i j : Fin n => if i = j then (0 : ℝ) else 1) = n ∧
    MetricTSP.tspOpt (fun i j : Fin n => if i = j then (0 : ℝ) else 1) =
      2 * cutLP (fun i j : Fin n => if i = j then (0 : ℝ) else 1) Finset.univ ∧
    MetricTSP.tspOpt (fun i j : Fin n => if i = j then (0 : ℝ) else 1) =
      DoublingMST.mstWeight (fun i j : Fin n => if i = j then (0 : ℝ) else 1) + 1 := by
  classical
  set u : Fin n → Fin n → ℝ := fun i j => if i = j then (0 : ℝ) else 1 with hu
  obtain ⟨hmet, hM, hK, _⟩ := uniform_metric_tight hn
  have h33 := claim_3_3 u hmet
  have hlow : (n : ℝ) ≤ MetricTSP.tspOpt u := by
    have := le_trans (le_max_right _ _) h33.1
    rw [hK] at this; linarith
  have hup : MetricTSP.tspOpt u ≤ n := by
    unfold MetricTSP.tspOpt
    have htour : MetricTSP.tourCost u (Equiv.refl _) = n := by
      unfold MetricTSP.tourCost
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hne : ∀ i : Fin (m + 2), i ≠ finRotate (m + 2) i := by
        intro i h
        rw [finRotate_apply] at h
        have : (1 : Fin (m + 2)) = 0 := by
          have h' := congrArg (fun z => z - i) h
          simp only [sub_self, add_sub_cancel_left] at h'
          exact h'.symm
        exact absurd this (by simp)
      simp only [Equiv.refl_apply, hu]
      rw [Finset.sum_congr rfl (fun i _ => if_neg (hne i))]
      simp
    refine csInf_le ⟨0, ?_⟩ ⟨Equiv.refl _, htour.symm⟩
    rintro t ⟨π, rfl⟩
    unfold MetricTSP.tourCost
    exact Finset.sum_nonneg (fun i _ => by simp only [hu]; split_ifs <;> norm_num)
  have hT : MetricTSP.tspOpt u = n := le_antisymm hup hlow
  refine ⟨hT, ?_, ?_⟩
  · rw [hT, hK]; ring
  · rw [hT, hM]; ring
