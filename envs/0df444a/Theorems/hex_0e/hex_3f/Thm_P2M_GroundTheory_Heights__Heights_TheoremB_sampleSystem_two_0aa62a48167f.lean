-- Prove2me | Theorems.hex_0e.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_0aa62a48167f
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_0aa62a48167f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:27.957185+00:00
-- url     : https://prove2.me/theorems/0e3f9db1-2cea-5305-a704-3c4378161ecb
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B sample System two 0aa62a48167f: P2 M Ground Theory Heights  Heights Theorem B sample System two 0aa62a48167f
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B sample System two 0aa62a48167f construction uses the P2 M Ground Theory Heights  Heights Theorem B sample System two 0aa62a48167f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L724-L740
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L724-L740

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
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
attribute [instance] VolumeSystem.compFintype VolumeSystem.clGroup VolumeSystem.clModule

theorem P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_0aa62a48167f (B : ℤ) :
    let VS := sampleSystem 2 (by norm_num)
    VS.P B = C 2 * (antisymDelta (Fin d1.f) d1.N * sampleForm) ∧
      VS.hFl = antisymDelta (Fin d1.f) d1.N * sampleForm ∧
      sampleForm ∈ invForms d1 ∧ sampleForm ≠ 0 ∧ VS.P B ≠ 0 ∧ VS.RB B ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«sampleSystem_two» := P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_0aa62a48167f
