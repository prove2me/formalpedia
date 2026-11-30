-- Prove2me | Theorems.hex_11.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_DecompositionBound_hypotheses_inhabited_3782fe01632f
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_DecompositionBound_hypotheses_inhabited_3782fe01632f
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:13:27.963941+00:00
-- url     : https://prove2.me/theorems/115ce0c6-748b-4aa0-813b-819e5ef2610a
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B Decomposition Bound hypotheses inhabited 3782fe01632f: P2 M Ground Theory Heights  Heights Theorem B Decomposition Bound hypotheses inhabited 3782fe01632f
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B Decomposition Bound hypotheses inhabited 3782fe01632f construction uses the P2 M Ground Theory Heights  Heights Theorem B Decomposition Bound hypotheses inhabited 3782fe01632f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/Statements.lean#L437-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/Statements.lean#L437-L441

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_d9.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagBasic
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Theorems.hex_d5.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CharacterBound_hypotheses_inhabited_d27e13b1c390
import Theorems.hex_e1.hex_63.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_LemmaA_hypotheses_inhabited_db910e8699fe
import Theorems.hex_d8.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_PlueckerHadamard_hypotheses_inhabited_af9d0b9b23c8
import Theorems.hex_d6.hex_30.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchurPowerSumCoefficient_hypotheses_inhabited_32aa544f21a3
import Theorems.hex_54.hex_99.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Section2_hypotheses_inhabited_2342196bac3b
import Theorems.hex_79.hex_65.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Section3_hypotheses_inhabited_6b2680fde2e6
import Theorems.hex_d6.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SmallRankBound_hypotheses_inhabited_4ec382f0f031

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)

theorem P2M_GroundTheory_Heights__Heights_TheoremB_DecompositionBound_hypotheses_inhabited_3782fe01632f :
    IsWallFamily d1 (unitWallFamily d1) ∧
      ∃ V' : Submodule ℝ (LamPoly d1), V' ≤ vSpace d1 ∧ Disjoint (uSpace d1) V' ∧
        uSpace d1 ⊔ V' = vSpace d1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«DecompositionBound».«hypotheses_inhabited» := P2M_GroundTheory_Heights__Heights_TheoremB_DecompositionBound_hypotheses_inhabited_3782fe01632f
