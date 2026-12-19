-- Prove2me | Theorems.hex_10.hex_7c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archOp_comm
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archOp_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:38:08.074009+00:00
-- url     : https://prove2.me/theorems/107c6acf-beae-5a39-aa8a-e7a668abc958
-- title:
--   Cuspidal Spectrum: arch Op comm
-- statement:
--   The Cuspidal Spectrum construction uses the arch Op comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmptyOps.lean#L100-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmptyOps.lean#L100-L107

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.archOp_comm {κ : archGroup K n → ℂ} (hκ : (isExpLieAlgebra K n).IsTestFunction κ)
    (S : CuspL2 μ →L[ℂ] CuspL2 μ) (hS : ∀ a, S ∘L archRepT μ a = archRepT μ a ∘L S) (x : CuspL2 μ) :
    S (archOp μ ν hκ x) = archOp μ ν hκ (S x) := by sorry
