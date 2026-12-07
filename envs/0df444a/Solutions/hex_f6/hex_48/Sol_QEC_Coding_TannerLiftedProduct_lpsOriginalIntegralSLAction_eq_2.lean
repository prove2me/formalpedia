-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegralSLAction_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:36:06.393541+00:00
-- url     : https://prove2.me/submissions/1c2799a4-db4b-4bd2-95ca-c17fd8f599f0

import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
import Definitions.hex_2d.hex_66.Def_QEC_Coding_ExpanderCodes_LPSHeckeCosetCover
import Definitions.hex_db.hex_12.Def_QEC_Coding_ExpanderCodes_LPSHeckeCoefficients
import Definitions.hex_56.hex_55.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeModularBranches
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter Topology
open scoped UpperHalfPlane MatrixGroups
noncomputable section
theorem solution (g : SL(2,ℤ)) (τ : ℍ) :
    g • τ = Matrix.SpecialLinearGroup.mapGL ℝ g • τ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
