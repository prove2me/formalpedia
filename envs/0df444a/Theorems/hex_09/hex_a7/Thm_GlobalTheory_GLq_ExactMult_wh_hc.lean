-- Prove2me | Theorems.hex_09.hex_a7.Thm_GlobalTheory_GLq_ExactMult_wh_hc
-- name    : GlobalTheory.GLq.ExactMult.wh_hc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:14.489146+00:00
-- url     : https://prove2.me/theorems/09a79768-3904-5db7-abbd-d04cf4e894f4
-- title:
--   Exact Mult: wh hc
-- statement:
--   The Exact Mult construction uses the wh hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceUnitriangularColumnVanishingIdempotentEqSum.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceUnitriangularColumnVanishingIdempotentEqSum.lean#L54-L61

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
import Definitions.hex_87.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivatives
import Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTail
import Definitions.hex_a7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsMirabolicConjInvariantTwistedTailMeanFun
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GgOneAndIsClass
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionRestrictionIsClassFunction
import Definitions.hex_8b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GelfandGraevCharacterGLnNormAndReciprocityStatement
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceUnitriangularColumnVanishingIdempotentEqSum
import Theorems.hex_15.hex_6c.Thm_GlobalTheory_GLm_GGSum_wh_hc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ExactMult
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.ExactMult.wh_hc (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (a b : ℕ) (α : Gn g a → ℂ) (β : Gn g b → ℂ)
    (hα : IsClass α) (hβ : IsClass β) : wh ψ (hc a b α β (a + b)) = wh ψ α * wh ψ β := by sorry
