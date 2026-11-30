-- Prove2me | Theorems.hex_1d.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_point_1492dd6f2aa9
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_point_1492dd6f2aa9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:40:51.933414+00:00
-- url     : https://prove2.me/theorems/1d87e29b-610a-5ade-bdaf-e99db9f7591a
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic line Fuller point 1492dd6f2aa9: P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic line Fuller point 1492dd6f2aa9
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic line Fuller point 1492dd6f2aa9 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic line Fuller point 1492dd6f2aa9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L316-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L316-L321

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_point_1492dd6f2aa9 : (fun _ => (1 : ℂ)) ∈
    mcPts (mCoordIdeal LineFuller.lineFullerZero.y) \ LineFuller.lineFullerZero.Bd := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ShortIsotropic».«lineFuller_point» := P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_point_1492dd6f2aa9
