-- Prove2me | solution 1 for PositivityTheory.Xgf.Aniso.hf_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:39:00.785337+00:00
-- url     : https://prove2.me/submissions/30010b0c-0c0c-46fd-ab14-212f9b14044a

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Theorems.hex_cb.hex_8c.Thm_PositivityTheory_Xgf_Aniso_star_smul_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.Aniso
variable {R : Type} [CommRing R] [StarRing R] {I : Type} [Fintype I] [DecidableEq I]
namespace PositivityTheory.Xgf.Aniso
theorem _root_.solution (G : Matrix I I R) (a : R) (x y : I → R) : hf G x (a • y) = star a * hf G x y := by
  rw [hf, hf, star_smul_vec, mulVec_smul, dotProduct_smul, smul_eq_mul]
end PositivityTheory.Xgf.Aniso
