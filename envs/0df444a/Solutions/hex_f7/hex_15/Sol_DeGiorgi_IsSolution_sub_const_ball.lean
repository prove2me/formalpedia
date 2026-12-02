-- Prove2me | solution 1 for DeGiorgi.IsSolution.sub_const_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:32:49.454413+00:00
-- url     : https://prove2.me/submissions/56c7c9e7-5deb-4ed5-9e75-4962b77c8f25

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Theorems.hex_4a.hex_b9.Thm_DeGiorgi_IsSubsolution_sub_const_ball
import Theorems.hex_1b.hex_0a.Thm_DeGiorgi_IsSupersolution_sub_const_ball

set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
namespace IsSolution
theorem _root_.solution
    {c : E} {r : ℝ} (hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsol : IsSolution A u) (k : ℝ) :
    IsSolution A (fun x => u x - k) := by
  exact ⟨hsol.1.sub_const_ball (d := d) hr k, hsol.2.sub_const_ball (d := d) hr k⟩
end IsSolution
end DeGiorgi
