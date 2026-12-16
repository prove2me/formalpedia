-- Prove2me | Theorems.hex_2d.hex_b3.Thm_GlobalTheory_CentCls_exists_finset_cosets
-- name    : GlobalTheory.CentCls.exists_finset_cosets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:12:09.0234+00:00
-- url     : https://prove2.me/theorems/2db37dbd-1fc4-51a7-ac15-a7b37203f750
-- title:
--   Cent Cls: exists finset cosets
-- statement:
--   The Cent Cls construction uses the exists finset cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClassNumberCentraliserTorusSeparable.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClassNumberCentraliserTorusSeparable.lean#L15-L27

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_30.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultLabelRank
import Definitions.hex_1d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCentralizerOfCommutePadicPointsSpliStatement
import Definitions.hex_43.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiPNeighborhoodInLevelSubgroup
import Definitions.hex_d5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TCAlt
import Definitions.hex_e8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeCentraliserClassNumberFiniteBorelStatement
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassNumberCentraliserTorusSeparable
import Theorems.hex_bb.hex_f5.Thm_GlobalTheory_CongruenceIndex_exists_finset_cosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.CentCls

theorem GlobalTheory.CentCls.exists_finset_cosets {A : Type} [Group A] (U₀ U : Subgroup A) (h : U.relIndex U₀ ≠ 0) :
    ∃ F : Finset A, ∀ u ∈ U₀, ∃ f ∈ F, f ∈ U₀ ∧ ∃ v ∈ U, u = f * v := by sorry
