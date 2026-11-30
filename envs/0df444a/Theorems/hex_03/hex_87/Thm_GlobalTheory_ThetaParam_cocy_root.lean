-- Prove2me | Theorems.hex_03.hex_87.Thm_GlobalTheory_ThetaParam_cocy_root
-- name    : GlobalTheory.ThetaParam.cocy_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:32:16.983853+00:00
-- url     : https://prove2.me/theorems/038764cb-4292-576a-bfe7-ff7d66eb25d5
-- title:
--   Theta Param: cocy root
-- statement:
--   The Theta Param construction uses the cocy root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L300-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L300-L304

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

theorem GlobalTheory.ThetaParam.cocy_root {Λ : AddSubgroup ℂ} {G : ℂ → ℂ} (hG : ∃ z, G z ≠ 0)
    (h : ∀ ω ∈ Λ, ∀ z, U1 Λ ω G z = (if ω / 2 ∈ Λ then 1 else -1) * G z)
    {a b : ℂ} {m n : ℕ} (ha : (m : ℂ) * a ∈ Λ) (hb : (n : ℂ) * b ∈ Λ) :
    cocy Λ a b ^ (m * n * 2) = 1 := by sorry
