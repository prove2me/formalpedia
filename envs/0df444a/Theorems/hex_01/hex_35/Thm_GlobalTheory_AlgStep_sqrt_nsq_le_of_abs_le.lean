-- Prove2me | Theorems.hex_01.hex_35.Thm_GlobalTheory_AlgStep_sqrt_nsq_le_of_abs_le
-- name    : GlobalTheory.AlgStep.sqrt_nsq_le_of_abs_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:13:39.426131+00:00
-- url     : https://prove2.me/theorems/01353722-e049-578c-9c1b-4618f152bf3b
-- title:
--   Alg Step: sqrt nsq le of abs le
-- statement:
--   The Alg Step construction uses the sqrt nsq le of abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqrtNsqLeOfAbsLe.lean#L88-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqrtNsqLeOfAbsLe.lean#L88-L98

import Mathlib
import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_e8.hex_00.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_SumOfSquaresIdentityHolds
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_41.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhoNNormLeAndCasimirArith
import Definitions.hex_15.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KtypesWithinSteps
import Definitions.hex_71.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqrtNsqLeOfAbsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.AlgStep

theorem GlobalTheory.AlgStep.sqrt_nsq_le_of_abs_le {n : ℕ} (lam : Fin n → ℝ) (b : ℝ) (h : ∀ a, |lam a| ≤ b ^ 2) :
    Real.sqrt (nsq lam) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * b ^ 2 := by sorry
