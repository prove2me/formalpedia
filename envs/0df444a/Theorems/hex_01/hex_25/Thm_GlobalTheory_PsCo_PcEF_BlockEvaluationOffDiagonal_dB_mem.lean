-- Prove2me | Theorems.hex_01.hex_25.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_dB_mem
-- name    : GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.dB_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:10.652203+00:00
-- url     : https://prove2.me/theorems/0125ecb2-ea79-5532-bb41-f3ac6a867ff2
-- title:
--   Block Evaluation Off Diagonal: d B mem
-- statement:
--   The Block Evaluation Off Diagonal construction uses the d B mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L79-L79

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev blockAlg detbP)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.dB_mem (ε : Fin n → Bool) : dB ε ∈ blockAlg ε := by sorry
