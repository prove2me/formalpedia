-- Prove2me | Theorems.hex_15.hex_ec.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_character_mul_inv
-- name    : GroundTheory.Automorphic.SchurOrthogonality.integral_character_mul_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:51:02.21727+00:00
-- url     : https://prove2.me/theorems/15ec0ead-a7b5-561d-8532-2a9dd34c9cd2
-- title:
--   Schur Orthogonality: integral character mul inv
-- statement:
--   The Schur Orthogonality construction uses the integral character mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L187-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L187-L277

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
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
open MeasureTheory Topology Set Function ComplexConjugate Module
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal]
variable [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] {ν : Measure (G ⧸ Z)}
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant] [CompactSpace (G ⧸ Z)]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
open Classical

theorem GroundTheory.Automorphic.SchurOrthogonality.integral_character_mul_inv (hπs : IsSmooth π) (hσs : IsSmooth σ) [π.IsIrreducible]
    [σ.IsIrreducible] (h1 : ∀ z ∈ Z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, π z v = c • v)
    (hc : SameCentralCharacter Z π σ) :
    ∫ q : G ⧸ Z, character π q.out * character σ q.out⁻¹ ∂ν =
      if Nonempty (π.Equiv σ) then (ν.real univ : ℂ) else 0 := by sorry
