-- Prove2me | Theorems.hex_30.hex_cb.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_add_right
-- name    : GroundTheory.Automorphic.SchurOrthogonality.pairing_add_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:35.913599+00:00
-- url     : https://prove2.me/theorems/30cb2ae3-4a9b-558f-b4be-38994815b5cf
-- title:
--   Schur Orthogonality: pairing add right
-- statement:
--   The Schur Orthogonality construction uses the pairing add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L213-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L213-L222

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {Z ν} {π : Representation ℂ G V} {σ : Representation ℂ G W}
  [ν.IsInvInvariant] (hπ : IsSquareIntegrable Z ν π) (hσ : IsSquareIntegrable Z ν σ)
  (hc : SameCentralCharacter Z π σ) (hπs : IsSmooth π) (hσs : IsSmooth σ)
include hπ hσ hc hπs hσs

theorem GroundTheory.Automorphic.SchurOrthogonality.pairing_add_right (v : V) (φ : smoothVectors (Representation.dual π)) (w : W)
    (ψ₁ ψ₂ : smoothVectors (Representation.dual σ)) :
    pairing Z ν π σ v φ w ((ψ₁ + ψ₂ : smoothVectors (Representation.dual σ)) : Module.Dual ℂ W) =
      pairing Z ν π σ v φ w ψ₁ + pairing Z ν π σ v φ w ψ₂ := by sorry
