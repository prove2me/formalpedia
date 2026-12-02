-- Prove2me | solution 1 for DeGiorgi.unitBallDilate_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:47:59.523573+00:00
-- url     : https://prove2.me/submissions/553eae3d-852a-4924-abd4-2f72439c507f

import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
import Definitions.hex_dc.hex_bf.Def_DeGiorgi_UnitBallApproximationCore_Rescaling

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution (lam : ℝ) (u : E → ℝ) (x : E) :
    unitBallDilate (d := d) lam u x = u (lam⁻¹ • x) := rfl
end DeGiorgi
