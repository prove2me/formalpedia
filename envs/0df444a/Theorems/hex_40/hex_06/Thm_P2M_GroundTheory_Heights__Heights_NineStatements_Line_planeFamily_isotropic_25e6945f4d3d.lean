-- Prove2me | Theorems.hex_40.hex_06.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_Line_planeFamily_isotropic_25e6945f4d3d
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_Line_planeFamily_isotropic_25e6945f4d3d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:47.841977+00:00
-- url     : https://prove2.me/theorems/400681a4-5fc5-599c-9a7d-695312ac4d36
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Line plane Family isotropic 25e6945f4d3d: P2 M Ground Theory Heights  Heights Nine Statements Line plane Family isotropic 25e6945f4d3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Line plane Family isotropic 25e6945f4d3d construction uses the P2 M Ground Theory Heights  Heights Nine Statements Line plane Family isotropic 25e6945f4d3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L293-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L293-L297

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
attribute [instance] CuspFamily.fintype CuspFamily.commRing CuspFamily.addCommGroup CuspFamily.module
open GroundTheory.Heights₂.Heights.NineStatements.Line
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_NineStatements_Line_planeFamily_isotropic_25e6945f4d3d (z : (Σ _ : Unit, Fin 2) → ℂ) :
    ∃ I : Submodule ((planeFamily II hII).O ((planeFamily II hII).comp z))
        ((planeFamily II hII).abelian₂ ((planeFamily II hII).comp z)),
      I ≠ ⊥ ∧ IsSaturated I ∧ IsIsoSub ((planeFamily II hII).cusp _).form I ∧ 0 < (planeFamily II hII).Nz z I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«Line».«planeFamily_isotropic» := P2M_GroundTheory_Heights__Heights_NineStatements_Line_planeFamily_isotropic_25e6945f4d3d
