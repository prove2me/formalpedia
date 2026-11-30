-- Prove2me | Theorems.hex_47.hex_a0.Thm_GlobalTheory_NormSum_KernelAt_norm_le_one_of_isIntegral
-- name    : GlobalTheory.NormSum.KernelAt.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:03:50.202242+00:00
-- url     : https://prove2.me/theorems/47a0d731-4c44-5d07-9d44-464bc0d4d55d
-- title:
--   Kernel At: norm le one of is Integral
-- statement:
--   The Kernel At construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L126-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L126-L144

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
import Theorems.hex_5f.hex_48.Thm_GlobalTheory_HeckeVal_norm_le_one_of_isIntegral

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
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.KernelAt

theorem GlobalTheory.NormSum.KernelAt.norm_le_one_of_isIntegral {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by sorry
