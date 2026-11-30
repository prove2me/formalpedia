-- Prove2me | Theorems.hex_3a.hex_2e.Thm_GlobalTheory_ConjPoint_isRat_of_forall_isConj
-- name    : GlobalTheory.ConjPoint.isRat_of_forall_isConj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:01:14.198589+00:00
-- url     : https://prove2.me/theorems/3a2e4c6e-86c0-584c-9b15-d2f102401249
-- title:
--   Conj Point: is Rat of forall is Conj
-- statement:
--   The Conj Point construction uses the is Rat of forall is Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalStarComplexMultiplicationPoints.lean#L181-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalStarComplexMultiplicationPoints.lean#L181-L191

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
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
open GlobalTheory GlobalTheory.ConjPoint
open PeriodPair Polynomial WeierstrassCurve
variable {L L' : PeriodPair} {σ : ℂ ≃+* ℂ}
variable {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}

theorem GlobalTheory.ConjPoint.isRat_of_forall_isConj {t : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ M, σ x = x) → IsConj L L σ t t) : IsRat L M t := by sorry
