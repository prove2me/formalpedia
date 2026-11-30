-- Prove2me | Theorems.hex_0d.hex_db.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_pairing_eq
-- name    : GroundTheory.Automorphic.SchurOrthogonality.exists_pairing_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:10:21.481866+00:00
-- url     : https://prove2.me/theorems/0ddb6353-bc95-420e-8362-88abacf44f50
-- title:
--   Schur Orthogonality: exists pairing eq
-- statement:
--   The Schur Orthogonality construction uses the exists pairing eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L420-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L420-L456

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
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}

theorem GroundTheory.Automorphic.SchurOrthogonality.exists_pairing_eq (hπ : IsAdmissible π) [π.IsIrreducible]
    (hπ2 : IsSquareIntegrable Z ν π) :
    ∃ k : ℂ, ∀ (v : V) (φ : smoothVectors (Representation.dual π)) (w : V)
      (ψ : smoothVectors (Representation.dual π)),
      pairing Z ν π π v φ w ψ = k * ((φ : Module.Dual ℂ V) w * (ψ : Module.Dual ℂ V) v) := by sorry
