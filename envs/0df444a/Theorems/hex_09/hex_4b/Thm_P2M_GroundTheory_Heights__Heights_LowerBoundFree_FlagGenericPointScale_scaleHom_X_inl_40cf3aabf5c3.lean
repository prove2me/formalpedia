-- Prove2me | Theorems.hex_09.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_X_inl_40cf3aabf5c3
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_X_inl_40cf3aabf5c3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:08:52.5968+00:00
-- url     : https://prove2.me/theorems/094b7ab9-b36f-4791-a84f-c091c1e06137
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom X inl 40cf3aabf5c3: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom X in
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom X inl 40cf3aabf5c3 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom X inl 40cf3aabf5c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtScale.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtScale.lean#L22-L24

import Mathlib
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_23.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtScale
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointScale
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {R : Type} [CommRing R]
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_X_inl_40cf3aabf5c3 (D : ComponentData II Ψ K ι Ω E) (s : K ⊕ (Ψ × Fin (D.N - 1)) → R) (β) :
    scaleHom D s (X (Sum.inl β)) = C (s β) * X (Sum.inl β) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagGenericPointScale».«scaleHom_X_inl» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_X_inl_40cf3aabf5c3
