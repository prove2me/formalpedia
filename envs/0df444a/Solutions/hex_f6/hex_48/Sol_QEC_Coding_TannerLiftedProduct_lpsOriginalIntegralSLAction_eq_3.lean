-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegralSLAction_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:57.210213+00:00
-- url     : https://prove2.me/submissions/9b6a531f-179d-4535-8e61-f4ec58c8a6d8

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Matrix.SpecialLinearGroup.mapGL; first | rfl | omega | ring | norm_num | simp_all | grind)
