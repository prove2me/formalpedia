-- Prove2me | Theorems.hex_3d.hex_a4.Thm_GlobalTheory_FormInner_exists_int_off
-- name    : GlobalTheory.FormInner.exists_int_off
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:09:50.217673+00:00
-- url     : https://prove2.me/theorems/3da4f559-afa7-52ae-a430-d3d1e0c70a3f
-- title:
--   Form Inner: exists int off
-- statement:
--   The Form Inner construction uses the exists int off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSplitOfGPl.lean#L36-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSplitOfGPl.lean#L36-L57

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelic
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlace
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlace
import Definitions.hex_3d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitOfGPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.HeightCounting
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FormInner
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open GlobalTheory.InertUmax

theorem GlobalTheory.FormInner.exists_int_off (z : AL L) : ∃ S : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield L))), ∃ Y ∈ ALint L,
    ∀ w ∉ S, ReciprocityTheory.Aut.compAt L w z = ReciprocityTheory.Aut.compAt L w Y := by sorry
