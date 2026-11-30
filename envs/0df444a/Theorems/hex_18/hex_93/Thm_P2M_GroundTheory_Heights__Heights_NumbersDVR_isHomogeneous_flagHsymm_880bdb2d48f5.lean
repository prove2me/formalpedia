-- Prove2me | Theorems.hex_18.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_flagHsymm_880bdb2d48f5
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_flagHsymm_880bdb2d48f5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:52:34.553471+00:00
-- url     : https://prove2.me/theorems/189306bd-f0cc-4dac-ab61-d943cdc18e8c
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR is Homogeneous flag Hsymm 880bdb2d48f5: P2 M Ground Theory Heights  Heights Numbers DVR is Homogeneous flag Hsymm 880bdb2d48f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR is Homogeneous flag Hsymm 880bdb2d48f5 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR is Homogeneous flag Hsymm 880bdb2d48f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L47-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L47-L61

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_flagHsymm_880bdb2d48f5 (N n : ℕ) : ∀ k c, (flagHsymm N n k c).IsHomogeneous c
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«isHomogeneous_flagHsymm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_flagHsymm_880bdb2d48f5
