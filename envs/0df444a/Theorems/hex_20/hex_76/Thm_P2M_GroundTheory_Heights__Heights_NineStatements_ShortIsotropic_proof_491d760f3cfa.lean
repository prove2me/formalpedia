-- Prove2me | Theorems.hex_20.hex_76.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_proof_491d760f3cfa
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_proof_491d760f3cfa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:40:53.122016+00:00
-- url     : https://prove2.me/theorems/2076574c-787d-52d8-b5de-9e07160bb8c8
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic proof 491d760f3cfa: P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic proof 491d760f3cfa
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic proof 491d760f3cfa construction uses the P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic proof 491d760f3cfa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L285-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L285-L286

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_proof_491d760f3cfa (D : FullerData II Ψ K ι Ω E Em) : ShortIsotropic.Statement D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ShortIsotropic».«proof» := P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_proof_491d760f3cfa
