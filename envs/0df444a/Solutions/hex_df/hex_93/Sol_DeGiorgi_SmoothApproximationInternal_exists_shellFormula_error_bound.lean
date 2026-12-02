-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exists_shellFormula_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:47.681777+00:00
-- url     : https://prove2.me/submissions/4276211c-0df4-4e02-aeed-f00b836965ea

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_63.hex_f4.Thm_DeGiorgi_SmoothApproximationInternal_exists_shellFormula_fderiv_bound
import Theorems.hex_f4.hex_f8.Thm_DeGiorgi_SmoothApproximationInternal_shellFormula_error_bound_at

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x, x ∈ unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n) →
        ‖unitBallShellFormula (d := d) ψ x‖ ≤ C * unitBallApproxEps n := by
  rcases exists_shellFormula_fderiv_bound (d := d) hψ with ⟨C, hC_nonneg, hC⟩
  exact ⟨C, hC_nonneg, fun n x hx => shellFormula_error_bound_at (d := d) hψ hC_nonneg hC hx⟩
end DeGiorgi.SmoothApproximationInternal
