-- Prove2me | Theorems.hex_15.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_hypotheses_inhabited_9d39a36238cc
-- name    : P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_hypotheses_inhabited_9d39a36238cc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T09:32:30.462379+00:00
-- url     : https://prove2.me/theorems/15fc0cc3-38ab-548a-bc09-56dc2a59848b
-- title:
--   P2 M Ground Theory Heights  Heights Ord Polynomial Localization hypotheses inhabited 9d39a36238cc: P2 M Ground Theory Heights  Heights Ord Polynomial Localization hypotheses inhabited 9d39a36238cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Ord Polynomial Localization hypotheses inhabited 9d39a36238cc construction uses the P2 M Ground Theory Heights  Heights Ord Polynomial Localization hypotheses inhabited 9d39a36238cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/Statements.lean#L181-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/Statements.lean#L181-L184

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Theorems.hex_01.hex_26.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSectionVertical_hypotheses_inhabited_25f0794614ab
import Theorems.hex_e1.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_hypotheses_inhabited_b7e6b352f62b
import Theorems.hex_83.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSwap_hypotheses_inhabited_286c010aa601
import Theorems.hex_08.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightLowerBound_hypotheses_inhabited_32f5e648d58c
import Theorems.hex_dd.hex_30.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightMul_hypotheses_inhabited_0cc03fe7f1d0
import Theorems.hex_94.hex_68.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecursion_hypotheses_inhabited_a59b12a05d49
import Theorems.hex_15.hex_33.Thm_P2M_GroundTheory_Heights__Heights_MahlerMul_hypotheses_inhabited_95e2ae5d82a5
import Theorems.hex_2a.hex_06.Thm_P2M_GroundTheory_Heights__Heights_MahlerSection_hypotheses_inhabited_066629c10381
import Theorems.hex_b9.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_SphereMeanLinear_hypotheses_inhabited_1fdf021d66be

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_hypotheses_inhabited_9d39a36238cc :
    (⊥ : Ideal ℤ).IsPrime ∧ (Ideal.map (C : ℤ →+* MvPolynomial Unit ℤ) ⊥).IsPrime := by sorry

alias «GroundTheory».«Heights₂».«Heights».«OrdPolynomialLocalization».«hypotheses_inhabited» := P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_hypotheses_inhabited_9d39a36238cc
