-- Prove2me | Theorems.hex_0e.hex_28.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_mul_monomial_816929737c4b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_mul_monomial_816929737c4b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:15:30.640493+00:00
-- url     : https://prove2.me/theorems/0e28200b-bcc0-55b5-b674-d1123841b046
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num mul monomial 816929737c4b: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num mul monomial 81692973
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num mul monomial 816929737c4b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num mul monomial 816929737c4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L68-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L68-L83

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_mul_monomial_816929737c4b {σ : Type*} [DecidableEq σ] (cls : σ → K → ℤ) (A : MvPolynomial σ ℤ)
    (t : σ →₀ ℕ) (Q : List (K → ℤ)) (W : Ideal (MRing ι O)) :
    classNum cls (A * monomial t 1) Q W = classNum cls A (classList cls t ++ Q) W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«classNum_mul_monomial» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_mul_monomial_816929737c4b
