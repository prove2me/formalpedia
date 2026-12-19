-- Prove2me | solution 1 for CVQKD.Resolution.parameterMatrix_phase_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:23.583781+00:00
-- url     : https://prove2.me/submissions/4046e06e-e1b9-4b05-8d69-d096695ab546

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
namespace CVQKD.Resolution
open CVQKD.Fock

private def complexPhaseIsometry (z : ℂ) (hz : ‖z‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ z
    (by intro h; simp [h] at hz)).restrictScalars ℝ
  norm_map' x := by simp [hz]
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (z : ℂ) (hz : ‖z‖ = 1) :
    MeasurePreserving (fun A : ParameterMatrix => z • A) := by
  exact volume_preserving_pi (fun _ : Fin 2 => volume_preserving_pi
    (fun _ : Fin 2 => (complexPhaseIsometry z hz).measurePreserving))
