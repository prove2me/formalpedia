-- Prove2me | solution 1 for CVQKD.Resolution.one_sub_mul_conjTranspose_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:59.206411+00:00
-- url     : https://prove2.me/submissions/94f7b16e-dd9c-4e89-8666-03789a68cb9f

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_4f.hex_ee.Thm_CVQKD_Resolution_mixed_isUnit

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (Z A : ParameterMatrix)
    (hZ : Z ∈ matrixBall) (hA : A ∈ matrixBall) : IsUnit (1 - Z * A.conjTranspose) := by
  have h := mixed_isUnit Z.conjTranspose A.conjTranspose
    ((conjTranspose_mem_matrixBall_iff Z).mpr hZ)
    ((conjTranspose_mem_matrixBall_iff A).mpr hA)
  simpa only [conjTranspose_conjTranspose] using h
