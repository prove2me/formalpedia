-- Prove2me | Theorems.hex_11.hex_06.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_det_bM
-- name    : GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.det_bM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:10.655239+00:00
-- url     : https://prove2.me/theorems/11065b04-d137-5771-b844-0302870cadb9
-- title:
--   Block Evaluation Off Diagonal: det b M
-- statement:
--   The Block Evaluation Off Diagonal construction uses the det b M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L45-L46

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

theorem GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.det_bM {ε : Fin n → Bool} {k : Mat n} (hk : k ∈ Formalism.REAL.Kset ε) : evB ε k (bM ε).det = k.det := by sorry
