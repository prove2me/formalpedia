-- Prove2me | Theorems.hex_06.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_perm_2e9b26700be7
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_perm_2e9b26700be7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:16:19.097475+00:00
-- url     : https://prove2.me/theorems/060526f9-3f3e-5105-84dd-f648ab58b37d
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num perm 2e9b26700be7: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num perm 2e9b26700be7
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num perm 2e9b26700be7 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num perm 2e9b26700be7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L21-L25

import Mathlib
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
variable {K : Type} [DecidableEq K] {ι : K → Type}
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_perm_2e9b26700be7 {σ : Type*} (cls : σ → K → ℤ) (H : MvPolynomial σ ℤ) {L₁ L₂ : List (K → ℤ)}
    (h : L₁.Perm L₂) (W : Ideal (MRing ι O)) : classNum cls H L₁ W = classNum cls H L₂ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«classNum_perm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_perm_2e9b26700be7
