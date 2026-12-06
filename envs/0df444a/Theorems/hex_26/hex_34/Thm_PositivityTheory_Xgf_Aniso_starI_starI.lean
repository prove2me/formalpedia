-- Prove2me | Theorems.hex_26.hex_34.Thm_PositivityTheory_Xgf_Aniso_starI_starI
-- name    : PositivityTheory.Xgf.Aniso.starI_starI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:36:35.789087+00:00
-- url     : https://prove2.me/theorems/26343aae-8e24-5b59-bf9c-49296a0c356e
-- title:
--   Aniso: star I star I
-- statement:
--   The Aniso construction uses the star I star I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L81-L83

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

theorem PositivityTheory.Xgf.Aniso.starI_starI (m : Ideal R) : starI (starI m) = m := by sorry
