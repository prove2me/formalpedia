-- Prove2me | solution 1 for DeGiorgi.smoothTransition_nnnorm_deriv_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:46:58.890933+00:00
-- url     : https://prove2.me/submissions/d4446515-7f45-4560-a899-2434262abb09

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open Real
namespace DeGiorgi
theorem _root_.solution :
    ∀ x : ℝ, ‖deriv smoothTransition x‖₊ ≤ Mst :=
  smoothTransition_nnnorm_deriv_bounded.choose_spec
end DeGiorgi
