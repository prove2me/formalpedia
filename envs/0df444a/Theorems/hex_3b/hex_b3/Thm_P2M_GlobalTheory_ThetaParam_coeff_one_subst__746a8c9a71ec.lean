-- Prove2me | Theorems.hex_3b.hex_b3.Thm_P2M_GlobalTheory_ThetaParam_coeff_one_subst__746a8c9a71ec
-- name    : P2M_GlobalTheory_ThetaParam_coeff_one_subst__746a8c9a71ec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:20:26.821162+00:00
-- url     : https://prove2.me/theorems/3bb39551-4c2f-4906-aabd-bdcd0ddf8e97
-- title:
--   P2 M Global Theory Theta Param coeff one subst  746a8c9a71ec: P2 M Global Theory Theta Param coeff one subst  746a8c9a71ec
-- statement:
--   The P2 M Global Theory Theta Param coeff one subst  746a8c9a71ec construction uses the P2 M Global Theory Theta Param coeff one subst  746a8c9a71ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L154-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L154-L159

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaParam
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_ThetaParam_coeff_one_subst__746a8c9a71ec {a : PowerSeries ℂ_[p]} (ha : constantCoeff a = 0) (f : PowerSeries ℂ_[p]) :
    coeff 1 (f.subst a : PowerSeries ℂ_[p]) = coeff 1 f * coeff 1 a := by sorry

alias «GlobalTheory».«ThetaParam».«coeff_one_subst'» := P2M_GlobalTheory_ThetaParam_coeff_one_subst__746a8c9a71ec
