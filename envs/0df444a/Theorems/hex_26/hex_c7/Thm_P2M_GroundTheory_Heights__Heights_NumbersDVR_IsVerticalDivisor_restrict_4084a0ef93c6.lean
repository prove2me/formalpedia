-- Prove2me | Theorems.hex_26.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_restrict_4084a0ef93c6
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_restrict_4084a0ef93c6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:55:14.579704+00:00
-- url     : https://prove2.me/theorems/26c77b80-dacd-4963-be33-c7c47be6fa25
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Is Vertical Divisor restrict 4084a0ef93c6: P2 M Ground Theory Heights  Heights Numbers DVR Is Vertical Divisor restrict 4084a0ef93c6
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Is Vertical Divisor restrict 4084a0ef93c6 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Is Vertical Divisor restrict 4084a0ef93c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L131-L136

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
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
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_restrict_4084a0ef93c6 {P H : Ideal (MRing ι O)} {ϖ : O} {b : K → ℤ} {f g : MRing ι O}
    (hD : IsVerticalDivisor P ϖ b f g) (hPH : P ≤ H) (hf : f ∉ H) (hg : g ∉ H) :
    IsVerticalDivisor H ϖ b f g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«IsVerticalDivisor».«restrict» := P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_restrict_4084a0ef93c6
