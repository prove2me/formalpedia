-- Prove2me | Theorems.hex_46.hex_0f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archOp_comm_archCompact
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archOp_comm_archCompact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:38:16.272966+00:00
-- url     : https://prove2.me/theorems/460f325c-4cd9-5587-a52f-e20efa708b24
-- title:
--   Cuspidal Spectrum: arch Op comm arch Compact
-- statement:
--   The Cuspidal Spectrum construction uses the arch Op comm arch Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmptyOps.lean#L126-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmptyOps.lean#L126-L140

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.archOp_comm_archCompact {κ : archGroup K n → ℂ} (hκ : (isExpLieAlgebra K n).IsTestFunction κ)
    (hconj : ∀ k ∈ archCompact K n, ∀ a, κ (k * a * k⁻¹) = κ a) {k : archGroup K n}
    (hk : k ∈ archCompact K n) (x : CuspL2 μ) :
    archRepT μ k (archOp μ ν hκ x) = archOp μ ν hκ (archRepT μ k x) := by sorry
