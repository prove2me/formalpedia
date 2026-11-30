-- Prove2me | Theorems.hex_3c.hex_40.Thm_QEC_Coding_BDL26RXCohomology_differential0_eq
-- name    : QEC.Coding.BDL26RXCohomology.differential0_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T02:28:18.445433+00:00
-- url     : https://prove2.me/theorems/3c405dc0-cad7-4ff8-9c90-88acde49aba9
-- title:
--   BDL26 RXCohomology: differential0 eq
-- statement:
--   The materialized actual RX degree-zero differential is the raw matrix map.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXCohomology/Geometry.lean#L28-L31
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXCohomology/Geometry.lean#L28-L31

import Definitions.hex_86.hex_21.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Lifts
import Definitions.hex_16.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_RXPresentationCochain
import Definitions.hex_0c.hex_60.Def_QEC_Coding_FiniteAlternatingConstruction_RZCohomology_Representatives
import Definitions.hex_21.hex_c9.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Geometry
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXCohomology
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementCochainMaps BDL26RXDecoderAdapter BDL26ReplacementSupport
open BDL26RZMap1CoordinateBridge
open BDL26RXStagedRestriction MultiscaleDecoder
open scoped Classical BigOperators

theorem QEC.Coding.BDL26RXCohomology.differential0_eq (P : TannerSquarePresentation)
    (A : TannerSquareAdmissibleV4 P) (R : TannerSquareCellularRegular P) (S : OddScale) :
    tannerCoboundary0 (rxReplacementPresentation P S) = rxCoboundary0 P S := by sorry
