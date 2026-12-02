-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.contDiff_sphereOneBlend
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:13:41.121287+00:00
-- url     : https://prove2.me/submissions/2302e7c0-0709-4a1c-9e14-8ff931c7565d

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_0e.hex_13.Thm_DeGiorgi_myCutoff_contDiff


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
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (sphereOneBlend (d := d) ε) := by
  unfold sphereOneBlend
  simpa using
    (contDiff_const.sub (myCutoff_contDiff (d := d) (x₀ := (0 : E))
      (r := 1 - ε) (R := 1 + ε) (by linarith) (by linarith)))
end DeGiorgi.SmoothApproximationInternal
