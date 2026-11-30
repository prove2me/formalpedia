-- Prove2me | Theorems.hex_1f.hex_39.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_det_signMat_ne_zero_1b3fa7400ea7
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_det_signMat_ne_zero_1b3fa7400ea7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:41:08.208597+00:00
-- url     : https://prove2.me/theorems/1f390f34-d307-5d08-88d8-afa6ecaeeb70
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic det sign Mat ne zero 1b3fa7400ea7: P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic det sign Mat ne zero 1b3fa740
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic det sign Mat ne zero 1b3fa7400ea7 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic det sign Mat ne zero 1b3fa7400ea7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L83-L85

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
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_det_signMat_ne_zero_1b3fa7400ea7 (N j : ℕ) : (signMat N j).det ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ShortIsotropic».«det_signMat_ne_zero» := P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_det_signMat_ne_zero_1b3fa7400ea7
