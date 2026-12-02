-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.badAnnulusTwo_subset_sphereTwoControl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:13.940317+00:00
-- url     : https://prove2.me/submissions/062db44e-57ef-43ac-9215-dcb37c818a1a

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_2b.hex_9b.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_le_one_fifth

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
theorem _root_.solution (n : ℕ) :
    unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n) ⊆ sphereTwoControl (d := d) := by
  intro x hx
  have hε : unitBallApproxEps n ≤ (1 / 5 : ℝ) := unitBallApproxEps_le_one_fifth n
  constructor
  · linarith [hx.1, hε]
  · linarith [hx.2, hε]
end DeGiorgi.SmoothApproximationInternal
