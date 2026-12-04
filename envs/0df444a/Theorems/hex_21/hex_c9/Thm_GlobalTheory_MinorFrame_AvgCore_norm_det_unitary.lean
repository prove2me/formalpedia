-- Prove2me | Theorems.hex_21.hex_c9.Thm_GlobalTheory_MinorFrame_AvgCore_norm_det_unitary
-- name    : GlobalTheory.MinorFrame.AvgCore.norm_det_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:11:28.255366+00:00
-- url     : https://prove2.me/theorems/21c9e562-cc7b-589b-8d17-364d6f185bd5
-- title:
--   Avg Core: norm det unitary
-- statement:
--   The Avg Core construction uses the norm det unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AverageDetCharMonomialEqSumProdMinors.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AverageDetCharMonomialEqSumProdMinors.lean#L46-L47

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_3a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDetCharInvariantsLeSpanProdMaximalMinorsStatement
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariantsStatement
import Definitions.hex_87.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralDetCharacterFockColumnSubstitutionEqZeroStatement
import Definitions.hex_81.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalFockProjectionMaximalMinorsStatement
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AverageDetCharMonomialEqSumProdMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical MeasureTheory MvPolynomial
open GlobalTheory GlobalTheory.MinorFrame GlobalTheory.MinorFrame.AvgCore
variable {ι : Type} [Fintype ι] {a d : ℕ}

theorem GlobalTheory.MinorFrame.AvgCore.norm_det_unitary (u : Matrix.unitaryGroup (Fin a) ℂ) : ‖(u : Matrix (Fin a) (Fin a) ℂ).det‖ = 1 := by sorry
