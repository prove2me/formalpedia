-- Prove2me | Theorems.hex_43.hex_f9.Thm_P2M_GlobalTheory_EisensteinCongruence_residue_eq_zero_iff__edfe33ebc943
-- name    : P2M_GlobalTheory_EisensteinCongruence_residue_eq_zero_iff__edfe33ebc943
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:14:09.383785+00:00
-- url     : https://prove2.me/theorems/43f93e9b-db82-47f7-9c8e-6fa12eb27458
-- title:
--   P2 M Global Theory Eisenstein Congruence residue eq zero iff  edfe33ebc943: P2 M Global Theory Eisenstein Congruence residue eq zero iff  edfe33ebc943
-- statement:
--   The P2 M Global Theory Eisenstein Congruence residue eq zero iff  edfe33ebc943 construction uses the P2 M Global Theory Eisenstein Congruence residue eq zero iff  edfe33ebc943 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L220-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L220-L222

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsWeierstrassPMulOde
import Definitions.hex_d0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuotientEqLinearPowCharOfDerivativeEqZero
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_61.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThreeDistinctRoots
import Definitions.hex_ab.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPComplexMultiplicationCongruenceModPr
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
open GlobalTheory GlobalTheory.EisensteinCongruence

theorem P2M_GlobalTheory_EisensteinCongruence_residue_eq_zero_iff__edfe33ebc943 (W : ValuationSubring ℂ) (x : W) :
    IsLocalRing.residue W x = 0 ↔ (x : ℂ) ∈ W.nonunits := by sorry

alias «GlobalTheory».«EisensteinCongruence».«residue_eq_zero_iff'» := P2M_GlobalTheory_EisensteinCongruence_residue_eq_zero_iff__edfe33ebc943
