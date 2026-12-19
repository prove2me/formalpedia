-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.bernstein59_dense_scheduler_from_expanders
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:13:22.309194+00:00
-- url     : https://prove2.me/submissions/18e0b2d4-5ba9-4ef3-aad2-631f75c7af40

import Theorems.hex_f7.hex_63.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_boundary_specifications
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_a6.hex_90.Thm_AdaptiveRefresh_Main_amplified_refresh_event

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem denseLeafOfAmplified (amplified : (∀ (h : ℕ) (c : ℝ) (hc : 0 < c),
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1 / 2 → ValidGraph n G → G.length ≤ m →
      (∀ e ∈ G, e.weight = 1) → T ≤ (n + m + 2) ^ h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c))) :
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler := by
  have reference : BernsteinSamplerReference := by
    intro confidence positive
    obtain ⟨K, strength, bound⟩ := amplified 1 confidence positive
    refine ⟨K, strength, ?_⟩
    intro n m T eta G S etaPos etaSmall valid capacity unit horizon measurable
    exact bound n m T eta G S etaPos etaSmall valid capacity unit horizon measurable
  exact (scheduler_dense_boundaries_specifications.2.2.2.2.2.2.2.2.2.2) reference scheduler_installed_boundary_specifications

theorem solution :
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler :=
  denseLeafOfAmplified AdaptiveRefresh.Main.amplified_refresh_event

#print axioms solution
