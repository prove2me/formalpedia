-- Prove2me | Theorems.hex_07.hex_08.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_firstMinimum_le_period_norm_8b2c00d3639d
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_firstMinimum_le_period_norm_8b2c00d3639d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:35:41.869774+00:00
-- url     : https://prove2.me/theorems/070898a7-0b59-5795-8c07-5931d37ae059
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Fuller Data first Minimum le period norm 8b2c00d3639d: P2 M Ground Theory Heights  Heights Nine Statements Fuller Data first Minimum le period norm
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Fuller Data first Minimum le period norm 8b2c00d3639d construction uses the P2 M Ground Theory Heights  Heights Nine Statements Fuller Data first Minimum le period norm 8b2c00d3639d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CocycleZeroMemInvariants.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CocycleZeroMemInvariants.lean#L49-L51

import Mathlib
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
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
open GroundTheory.Heights₂.Heights.NineStatements.FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_firstMinimum_le_period_norm_8b2c00d3639d (z : (Σ k, ι k) → ℂ) {v : Fin D.N → Em} (hv : v ∈ D.herm.L) (hv0 : v ≠ 0) :
    D.lam1 z ≤ Real.sqrt (D.hodgeNormSq z v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FullerData».«firstMinimum_le_period_norm» := P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_firstMinimum_le_period_norm_8b2c00d3639d
