-- Prove2me | Theorems.hex_0a.hex_5b.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_conj_det_mul
-- name    : GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.conj_det_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:13:30.694702+00:00
-- url     : https://prove2.me/theorems/0a5b1439-04bd-531c-8a68-4ca062e3609e
-- title:
--   Block Evaluation Off Diagonal: conj det mul
-- statement:
--   The Block Evaluation Off Diagonal construction uses the conj det mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L60-L63

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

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

theorem GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.conj_det_mul {ε : Fin n → Bool} {k : Mat n} (hk : k ∈ Formalism.REAL.Kset ε) : conj k.det * k.det = 1 := by sorry
