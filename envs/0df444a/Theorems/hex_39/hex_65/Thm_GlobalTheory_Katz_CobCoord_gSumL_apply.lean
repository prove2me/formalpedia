-- Prove2me | Theorems.hex_39.hex_65.Thm_GlobalTheory_Katz_CobCoord_gSumL_apply
-- name    : GlobalTheory.Katz.CobCoord.gSumL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:27:41.160762+00:00
-- url     : https://prove2.me/theorems/39654180-d591-5e73-be02-80ed4e2f44c6
-- title:
--   Cob Coord: g Sum L apply
-- statement:
--   The Cob Coord construction uses the g Sum L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectedPDivGroupChartCoboundaryTwoCoord.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectedPDivGroupChartCoboundaryTwoCoord.lean#L61-L66

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalAtNilpotentXEqCoordinateStatement
import Definitions.hex_89.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupFormalLawCoordinatesStatement
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentEvalCommutesSubstAndAlgebraMapStatement
import Definitions.hex_32.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupChartCoboundaryTwoCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.CobCoord
variable (k : Type) [CommRing k] (A : Type) [CommRing A] [Bialgebra k A]

theorem GlobalTheory.Katz.CobCoord.gSumL_apply (t : A ⊗[k] A) :
    gSumL k A t = TensorProduct.assoc k A A A (Coalgebra.comul.rTensor A t) := by sorry
