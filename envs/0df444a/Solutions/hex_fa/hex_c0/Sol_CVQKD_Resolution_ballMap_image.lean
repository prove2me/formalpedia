-- Prove2me | solution 1 for CVQKD.Resolution.ballMap_image
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:10.413285+00:00
-- url     : https://prove2.me/submissions/387fa64f-76e9-4e3d-8b03-c99340669e10

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_3a.hex_fe.Thm_CVQKD_Resolution_ballMap_involution
import Theorems.hex_93.hex_3a.Thm_CVQKD_Resolution_ballMap_mem_matrixBall

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    ballMap A '' matrixBall = matrixBall := by
  apply Set.Subset.antisymm
  · rintro _ ⟨Z, hZ, rfl⟩
    exact ballMap_mem_matrixBall A Z hA hZ
  · intro Z hZ
    exact ⟨ballMap A Z, ballMap_mem_matrixBall A Z hA hZ, ballMap_involution A Z hA hZ⟩
