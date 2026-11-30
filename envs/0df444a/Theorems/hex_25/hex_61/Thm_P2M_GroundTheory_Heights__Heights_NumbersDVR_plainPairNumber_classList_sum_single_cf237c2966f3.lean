-- Prove2me | Theorems.hex_25.hex_61.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_sum_single_cf237c2966f3
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_sum_single_cf237c2966f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:14.575394+00:00
-- url     : https://prove2.me/theorems/25614633-772c-5d07-9ae0-000a60752277
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class List sum single cf237c2966f3: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class List sum single cf237c2966
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class List sum single cf237c2966f3 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class List sum single cf237c2966f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L56-L66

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
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_sum_single_cf237c2966f3 {σ : Type*} (cls : σ → K → ℤ) {r : ℕ} (a : Fin r → σ) :
    (classList cls (∑ j, Finsupp.single (a j) 1)).Perm (List.ofFn fun j => cls (a j)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«classList_sum_single» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_sum_single_cf237c2966f3
