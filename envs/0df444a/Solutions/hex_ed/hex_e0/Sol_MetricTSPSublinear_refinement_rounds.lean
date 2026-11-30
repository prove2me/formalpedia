-- Prove2me | solution 1 for MetricTSPSublinear.refinement_rounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:23:11.285597+00:00
-- url     : https://prove2.me/submissions/aeaeddd0-9ce9-4e63-b7ff-3b6d163d08bb

import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2
import Theorems.hex_85.hex_87.Thm_MetricTSPSublinear_cutLP_mono
import Theorems.hex_2d.hex_ea.Thm_MetricTSPSublinear_lemma_5_2_iterations

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ε Mhat : ℝ) (hε : 0 < ε) (hM : DoublingMST.mstWeight d ≤ Mhat) (hMpos : 0 < Mhat) (J : ℕ) (S : ℕ → Finset (Fin n))
    (hinc : ∀ j < J, cutLP d (S j) + ε * Mhat ≤ cutLP d (S (j + 1))) :
    (J : ℝ) ≤ 1 / ε := by
  have hempty : cutLP d (∅ : Finset (Fin n)) = 0 := by
    unfold cutLP
    have : {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible (∅ : Finset (Fin n)) x ∧
        t = ∑ e ∈ pairsIn (∅ : Finset (Fin n)), DoublingMST.edgeCost d e * x e} = {0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, -, rfl⟩
        simp [pairsIn]
      · rintro rfl
        refine ⟨fun _ => 0, ⟨fun _ => le_refl 0, fun A hA hne _ => ?_⟩, by simp [pairsIn]⟩
        exact absurd (Finset.subset_empty.mp hA) (Finset.nonempty_iff_ne_empty.mp hne)
    rw [this, csInf_singleton]
  have h0 : 0 ≤ cutLP d (S 0) := hempty ▸ cutLP_mono d hd ∅ (S 0) (Finset.empty_subset _)
  have hKM := (claim_3_2 d hd).2
  have hbound : cutLP d (S J) ≤ Mhat :=
    (cutLP_mono d hd (S J) Finset.univ (Finset.subset_univ _)).trans (hKM.trans hM)
  exact (lemma_5_2_iterations ε Mhat 1 hε hMpos one_pos J (fun j => cutLP d (S j)) h0 hbound hinc).1
