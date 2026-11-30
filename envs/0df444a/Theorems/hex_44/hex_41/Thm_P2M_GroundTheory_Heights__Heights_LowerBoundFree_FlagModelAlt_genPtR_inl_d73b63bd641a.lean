-- Prove2me | Theorems.hex_44.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:39:22.772996+00:00
-- url     : https://prove2.me/theorems/444150ba-b702-4ae3-931a-0ed6d053c558
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt gen Pt R inl d73b63bd641a: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt gen Pt R inl d73b63bd641a
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt gen Pt R inl d73b63bd641a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt gen Pt R inl d73b63bd641a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ValPolyLineX.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ValPolyLineX.lean#L50-L52

import Mathlib
import Definitions.hex_38.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_VarMapInjective
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_64.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ValPolyLineX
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagModelAlt
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) {R : Type} [CommRing R]
    (x : (Σ k, ι k) → R) (V : WedgeVals Pl R) (k : K) (t : ι k) :
    genPtR Pl x V ⟨Sum.inl k, t⟩ = X (Sum.inl (Sum.inl k)) * C (x ⟨k, t⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagModelAlt».«genPtR_inl» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a

attribute [defeq] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
