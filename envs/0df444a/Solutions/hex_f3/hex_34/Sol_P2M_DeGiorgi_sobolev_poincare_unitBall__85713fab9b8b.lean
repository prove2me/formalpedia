-- Prove2me | solution 1 for P2M_DeGiorgi_sobolev_poincare_unitBall__85713fab9b8b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:37:49.930264+00:00
-- url     : https://prove2.me/submissions/3658bbfd-f0ce-42a0-aba8-6e4f674ebd33

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_f3.hex_4f.Def_DeGiorgi_BallExtensionEstimates
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
import Theorems.hex_fe.hex_2a.Thm_DeGiorgi_sobolev_poincare_unitBall

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {u : E → ℝ}
    (hu : MemW1p (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ C : ℝ≥0∞, ∃ G : E → E,
      HasWeakGrad G u (Metric.ball (0 : E) 1) ∧
      eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
        (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))
        (volume.restrict (Metric.ball (0 : E) 1)) ≤
      C * eLpNorm (fun x => ‖G x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  have hfLp := hu.1
  choose gi hgi using hu.2
  let G : E → E := fun x => WithLp.toLp 2 (fun i => gi i x)
  let hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1) :=
    { memLp := hfLp
      weakGrad := G
      weakGrad_component_memLp := by
        intro i
        simpa [G, PiLp.toLp_apply] using (hgi i).1
      isWeakGrad := by
        intro i
        simpa [G, PiLp.toLp_apply] using (hgi i).2 }
  exact ⟨C_sobolevPoincare d p, G, hw.isWeakGrad,
    sobolev_poincare_unitBall hp hpd hw⟩
end DeGiorgi
