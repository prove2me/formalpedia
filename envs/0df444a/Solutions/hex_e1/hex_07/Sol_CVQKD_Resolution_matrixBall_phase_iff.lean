-- Prove2me | solution 1 for CVQKD.Resolution.matrixBall_phase_iff
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:21.634248+00:00
-- url     : https://prove2.me/submissions/6282860f-320b-4c19-8a6a-387657c656a3

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem phase_mul_conjTranspose (z : ℂ) (A : ParameterMatrix) :
    (z • A) * (z • A).conjTranspose = ‖z‖ ^ 2 • (A * A.conjTranspose) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (z : ℂ) (hz : ‖z‖ = 1) (A : ParameterMatrix) :
    z • A ∈ matrixBall ↔ A ∈ matrixBall := by
  simp only [matrixBall, mem_ofPred_eq, phase_mul_conjTranspose, hz, one_pow, one_smul]
