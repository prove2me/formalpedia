-- Prove2me | Theorems.hex_23.hex_ac.Thm_GlobalTheory_T_adMat_sq_mulVec_adSqEigenvectorMatrixUnitP
-- name    : GlobalTheory.T.adMat_sq_mulVec_adSqEigenvectorMatrixUnitP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:27:29.337131+00:00
-- url     : https://prove2.me/theorems/23acd5df-e058-43a8-b7f5-12d055623bef
-- title:
--   T: ad Mat sq mul Vec ad Sq Eigenvector Matrix Unit P
-- statement:
--   The T construction uses the ad Mat sq mul Vec ad Sq Eigenvector Matrix Unit P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdMatSqMulVecAdSqEigenvectorMatrixUnitPStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdMatSqMulVecAdSqEigenvectorMatrixUnitPStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ee.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdMatSqMulVecAdSqEigenvectorMatrixUnitP
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdMatSqMulVecAdSqEigenvectorMatrixUnitPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adMat_sq_mulVec_adSqEigenvectorMatrixUnitP : ∀ (p q : ℕ) (h : ℕ → ℝ) (ab : PIx p q), (adMat (aOf p q h) ^ 2) *ᵥ eigP ab.1 = (((rootP h ab.1 : ℝ) : ℂ) ^ 2) • eigP ab.1 := by sorry
