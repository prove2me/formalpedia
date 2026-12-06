-- Prove2me | solution 1 for PositivityTheory.Xgf.Aniso.starI_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:37:27.021314+00:00
-- url     : https://prove2.me/submissions/4ac9aca2-8a4a-49bf-a4da-db9fe9267a36

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian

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
theorem _root_.solution (m : Ideal R) [m.IsMaximal] : (starI m).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ fun y => ⟨star y, by rw [starRingEnd_apply, star_star]⟩
end PositivityTheory.Xgf.Aniso
