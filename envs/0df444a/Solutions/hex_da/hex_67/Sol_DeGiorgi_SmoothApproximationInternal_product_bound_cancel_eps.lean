-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.product_bound_cancel_eps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:17:26.545199+00:00
-- url     : https://prove2.me/submissions/d90e98a4-d691-4279-8356-66d31eeab20f

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution {Cder Cerr ε M : ℝ} (hε : 0 < ε) :
    1 * Cder + (Cerr * ε) * (M / (2 * ε)) ≤ Cder + Cerr * (M / 2) := by
  have key : (Cerr * ε) * (M / (2 * ε)) = Cerr * (M / 2) := by
    field_simp [hε.ne']
  linarith [key]
end DeGiorgi.SmoothApproximationInternal
