-- Prove2me | solution 1 for DeGiorgi.JNBall.measurableSet_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:14:39.680913+00:00
-- url     : https://prove2.me/submissions/8bbbdd0e-68fe-4a7f-9de9-f1efbd4adc64

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.JNBall
namespace DeGiorgi.JNBall
theorem _root_.solution {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    MeasurableSet b.carrier := measurableSet_ball
end DeGiorgi.JNBall
