-- Prove2me | solution 1 for MetricTSPSublinear.nn_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:59.685719+00:00
-- url     : https://prove2.me/submissions/a6ec11f1-6d52-4e83-99ba-efa8d4c7cfed

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_d7.hex_dc.Thm_MetricTSPSublinear_cutLP_nearest_neighbor_lb
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3
import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2

open MetricTSPSublinear in
theorem solution {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (δ : Fin n → ℝ) (hδ : ∀ u v, u ≠ v → δ u ≤ d u v) :
    ∑ v, δ v ≤ MetricTSP.tspOpt d ∧ ∑ v, δ v ≤ 2 * DoublingMST.mstWeight d := by
  classical
  have hne : ∀ v : Fin n, (Finset.univ.erase v).Nonempty := by
    intro v
    have : 1 < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, -, b, -, hab⟩ := Finset.one_lt_card.mp this
    by_cases ha : a = v
    · exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hab (ha.trans h.symm), Finset.mem_univ _⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩
  choose f hf hfmin using fun v => Finset.exists_min_image (Finset.univ.erase v) (d v) (hne v)
  have hfne : ∀ v, f v ≠ v := fun v => (Finset.mem_erase.mp (hf v)).1
  have hK := cutLP_nearest_neighbor_lb d hd Finset.univ f (fun v _ => Finset.mem_univ _)
    (fun v _ => hfne v)
    (fun v _ u _ huv => hfmin v u (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩))
  have hδf : ∑ v, δ v ≤ ∑ v, d v (f v) :=
    Finset.sum_le_sum (fun v _ => hδ v (f v) (hfne v).symm)
  have h1 := (claim_3_3 d hd).1
  have h2 := (claim_3_2 d hd).2
  have h3 := le_max_right (DoublingMST.mstWeight d) (2 * cutLP d Finset.univ)
  constructor <;> linarith
