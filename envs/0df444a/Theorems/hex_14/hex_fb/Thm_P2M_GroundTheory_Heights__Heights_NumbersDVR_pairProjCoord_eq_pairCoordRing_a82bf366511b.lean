-- Prove2me | Theorems.hex_14.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairProjCoord_eq_pairCoordRing_a82bf366511b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_pairProjCoord_eq_pairCoordRing_a82bf366511b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:13.235644+00:00
-- url     : https://prove2.me/theorems/14fb13f3-de48-4950-a2d0-d04453c95f76
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR pair Proj Coord eq pair Coord Ring a82bf366511b: P2 M Ground Theory Heights  Heights Numbers DVR pair Proj Coord eq pair Coord Ring a82bf366511b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR pair Proj Coord eq pair Coord Ring a82bf366511b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR pair Proj Coord eq pair Coord Ring a82bf366511b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L46-L53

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_pairProjCoord_eq_pairCoordRing_a82bf366511b {Φ : Type*} [Field Φ] [Algebra Ω Φ] (y : (Σ k, ι k) → Ω)
    (w : Module.Basis (Fin N) Ω E) (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E)
    (t : Fin N → Φ) : pairProjCoord y w φ φ' t = pairCoordRing y w φ φ' t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«pairProjCoord_eq_pairCoordRing» := P2M_GroundTheory_Heights__Heights_NumbersDVR_pairProjCoord_eq_pairCoordRing_a82bf366511b
