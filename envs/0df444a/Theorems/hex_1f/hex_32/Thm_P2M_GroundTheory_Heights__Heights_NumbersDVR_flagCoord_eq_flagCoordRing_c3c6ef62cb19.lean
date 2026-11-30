-- Prove2me | Theorems.hex_1f.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagCoord_eq_flagCoordRing_c3c6ef62cb19
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagCoord_eq_flagCoordRing_c3c6ef62cb19
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:39.047353+00:00
-- url     : https://prove2.me/theorems/1f32c906-c453-5509-8288-ac528357b2a9
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Coord eq flag Coord Ring c3c6ef62cb19: P2 M Ground Theory Heights  Heights Numbers DVR flag Coord eq flag Coord Ring c3c6ef62cb19
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Coord eq flag Coord Ring c3c6ef62cb19 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Coord eq flag Coord Ring c3c6ef62cb19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L43-L44

import Mathlib
import Definitions.hex_7a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutSpecialize
import Definitions.hex_0f.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTruncSpecialize
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_93.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutSpecialize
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type*} {ι : K → Type} {Ω : Type*} [Field Ω] {N M M' : ℕ} {E : Type*} [AddCommGroup E]
  [Module Ω E]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagCoord_eq_flagCoordRing_c3c6ef62cb19 {Φ : Type*} [Field Φ] [Algebra Ω Φ] (w e : Module.Basis (Fin N) Ω E)
    (t : Fin N → Φ) (k : ℕ) : flagCoord w e t k = flagCoordRing w e t k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagCoord_eq_flagCoordRing» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagCoord_eq_flagCoordRing_c3c6ef62cb19
