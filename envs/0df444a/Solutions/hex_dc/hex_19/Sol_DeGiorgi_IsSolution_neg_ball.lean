-- Prove2me | solution 1 for DeGiorgi.IsSolution.neg_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:33:11.435481+00:00
-- url     : https://prove2.me/submissions/b695dc6a-28a3-4a19-9209-ed07e6bd450d

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Theorems.hex_4a.hex_b4.Thm_DeGiorgi_IsSubsolution_neg_ball
import Theorems.hex_3b.hex_24.Thm_DeGiorgi_IsSupersolution_neg_ball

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
    (hsol : IsSolution A u) :
    IsSolution A (fun x => -u x) := by
  exact ⟨hsol.2.neg_ball (d := d) hr, hsol.1.neg_ball (d := d) hr⟩
end IsSolution
end DeGiorgi
