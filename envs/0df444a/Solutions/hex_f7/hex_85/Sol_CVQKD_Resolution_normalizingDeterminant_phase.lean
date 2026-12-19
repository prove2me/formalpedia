-- Prove2me | solution 1 for CVQKD.Resolution.normalizingDeterminant_phase
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:57.91592+00:00
-- url     : https://prove2.me/submissions/ff432f8b-0ab2-4984-85b0-007eca42161c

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
    normalizingDeterminant (z • A) = normalizingDeterminant A := by
  simp only [normalizingDeterminant_eq_re_det, phase_mul_conjTranspose, hz, one_pow, one_smul]
