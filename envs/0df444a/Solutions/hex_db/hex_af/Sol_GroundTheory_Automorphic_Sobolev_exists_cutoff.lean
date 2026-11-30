-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:09:02.169494+00:00
-- url     : https://prove2.me/submissions/cc0ae138-fee3-44b3-92c1-1f98df6f9717

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ tsupport χ ⊆ Metric.ball x₀ R ∧
      ∀ x ∈ Metric.ball x₀ (R / 2), χ x = 1 := by
  let bmp : ContDiffBump x₀ := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  refine ⟨bmp, bmp.contDiff, bmp.hasCompactSupport, fun x ↦ ⟨bmp.nonneg, bmp.le_one⟩, ?_, fun x hx ↦ ?_⟩
  · rw [bmp.tsupport_eq]
    exact Metric.closedBall_subset_ball (show 3 * R / 4 < R by linarith)
  · exact bmp.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
end GroundTheory.Automorphic.Sobolev
