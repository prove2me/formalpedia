-- Prove2me | Theorems.hex_23.hex_57.Thm_GlobalTheory_WeberCongruence_inv_natCast_mem
-- name    : GlobalTheory.WeberCongruence.inv_natCast_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:49.478032+00:00
-- url     : https://prove2.me/theorems/23570cd4-23b4-5bc5-8980-41fd436d3595
-- title:
--   Weber Congruence: inv nat Cast mem
-- statement:
--   The Weber Congruence construction uses the inv nat Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberInvariantCongruencesImaginaryQuadratic.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberInvariantCongruencesImaginaryQuadratic.lean#L50-L59

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_62.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFieldCmCurvesUnitDiscriminant
import Definitions.hex_29.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPComplexMultiplicationCongruenceModPrStatement
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctModStatement
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantCongruencesImaginaryQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.WeberCongruence

theorem GlobalTheory.WeberCongruence.inv_natCast_mem (W : ValuationSubring ℂ) {p m : ℕ} (hp : p.Prime)
    (h : (p : ℂ) ∈ W.nonunits) (hm : ¬ p ∣ m) : (m : ℂ)⁻¹ ∈ W := by sorry
