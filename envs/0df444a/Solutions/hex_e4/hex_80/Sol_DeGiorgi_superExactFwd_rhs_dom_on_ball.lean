-- Prove2me | solution 1 for DeGiorgi.superExactFwd_rhs_dom_on_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:16:32.77085+00:00
-- url     : https://prove2.me/submissions/54c0de6d-4061-40d7-be1b-702cc9605d13

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Theorems.hex_6a.hex_0e.Thm_DeGiorgi_superEpsSeq_pos
import Theorems.hex_79.hex_d6.Thm_DeGiorgi_superEpsSeq_le_one
import Theorems.hex_25.hex_f2.Thm_DeGiorgi_superExactShiftPow_le_one_add_rpow_of_pos
import Theorems.hex_db.hex_89.Thm_DeGiorgi_superExactShiftPow_nonneg


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {p s : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (_hs : 0 < s)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) s, 0 < u x) :
    ∀ n, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      |superExactShiftPow (superEpsSeq n) p (u x)| ≤ 1 + |u x| ^ p := by
  intro n
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hux : 0 < u x := hu_pos x hx
  have hpow_nonneg :
      0 ≤ superExactShiftPow (superEpsSeq n) p (u x) :=
    superExactShiftPow_nonneg (ε := superEpsSeq n) (a := p) (superEpsSeq_pos n)
  rw [abs_of_nonneg hpow_nonneg]
  exact superExactShiftPow_le_one_add_rpow_of_pos
    (ε := superEpsSeq n) (a := p) (t := u x)
    (superEpsSeq_pos n) (superEpsSeq_le_one n) hp hp1 hux
end DeGiorgi
