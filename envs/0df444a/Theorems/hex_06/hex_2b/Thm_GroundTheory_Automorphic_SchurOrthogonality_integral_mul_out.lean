-- Prove2me | Theorems.hex_06.hex_2b.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_mul_out
-- name    : GroundTheory.Automorphic.SchurOrthogonality.integral_mul_out
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:18:16.526581+00:00
-- url     : https://prove2.me/theorems/062b8b32-6776-4bb9-bf80-a1b6da1d133e
-- title:
--   Schur Orthogonality: integral mul out
-- statement:
--   The Schur Orthogonality construction uses the integral mul out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L63-L68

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
variable {G : Type*} [Group G] {Z : Subgroup G} {β : Type*} {F : G → β}
variable [Z.Normal]
variable [TopologicalSpace G] [TopologicalSpace β]
variable [IsTopologicalGroup G] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GroundTheory.Automorphic.SchurOrthogonality.integral_mul_out [ν.IsMulLeftInvariant] {F : G → E}
    (hF : ∀ g, ∀ z ∈ Z, F (g * z) = F g) (h : G) :
    ∫ q, F (h * q.out) ∂ν = ∫ q, F q.out ∂ν := by sorry
