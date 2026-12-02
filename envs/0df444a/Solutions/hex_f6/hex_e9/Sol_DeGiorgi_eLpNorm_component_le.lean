-- Prove2me | solution 1 for DeGiorgi.eLpNorm_component_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:11.079454+00:00
-- url     : https://prove2.me/submissions/0fcd9dfe-1a01-4186-ada8-ebd4a7bd580a

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (_hp : 0 < p) {F : E → E} {i : Fin d} {μ : Measure E}
    (_hF_aesm : AEStronglyMeasurable F μ) :
    eLpNorm (fun x => F x i) (ENNReal.ofReal p) μ ≤ eLpNorm F (ENNReal.ofReal p) μ := by
  refine eLpNorm_mono ?_
  intro x
  simpa using (PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (x := F x) (i := i))
end DeGiorgi
