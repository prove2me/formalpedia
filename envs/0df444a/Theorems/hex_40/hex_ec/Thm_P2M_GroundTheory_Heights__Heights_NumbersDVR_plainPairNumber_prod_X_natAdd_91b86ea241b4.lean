-- Prove2me | Theorems.hex_40.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_prod_X_natAdd_91b86ea241b4
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_prod_X_natAdd_91b86ea241b4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:16:49.032177+00:00
-- url     : https://prove2.me/theorems/40ecd69f-b1ff-43b5-984f-56d409053cf6
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number prod X nat Add 91b86ea241b4: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number prod X nat Add 91b86ea241b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number prod X nat Add 91b86ea241b4 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number prod X nat Add 91b86ea241b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L164-L169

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_prod_X_natAdd_91b86ea241b4 (N r : ℕ) :
    rename (Fin.natAdd N) (∏ j : Fin r, (X j : MvPolynomial (Fin r) ℤ)) =
      monomial (tailMono N r) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«prod_X_natAdd» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_prod_X_natAdd_91b86ea241b4
