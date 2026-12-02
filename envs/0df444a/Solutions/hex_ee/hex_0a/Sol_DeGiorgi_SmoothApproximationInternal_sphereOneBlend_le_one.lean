-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.sphereOneBlend_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:14:28.254705+00:00
-- url     : https://prove2.me/submissions/4fb76d57-6387-447a-befe-c01e5b85e4fa

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_6f.hex_8b.Thm_DeGiorgi_myCutoff_nonneg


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
theorem _root_.solution {ε : ℝ} {x : E} :
    sphereOneBlend (d := d) ε x ≤ 1 := by
  unfold sphereOneBlend
  linarith [myCutoff_nonneg (x₀ := (0 : E)) (r := 1 - ε) (R := 1 + ε) x]
end DeGiorgi.SmoothApproximationInternal
