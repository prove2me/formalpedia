-- Prove2me | Theorems.hex_01.hex_f9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_uAction_of_commute
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.uAction_of_commute
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:38:22.637293+00:00
-- url     : https://prove2.me/theorems/01f9a2ff-11eb-5b07-85ce-ebd7854c5b08
-- title:
--   Is Exp Lie Algebra: u Action of commute
-- statement:
--   The Is Exp Lie Algebra construction uses the u Action of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmptyOps.lean#L43-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmptyOps.lean#L43-L66

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction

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
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.uAction_of_commute (S : E →L[ℂ] E) (hS : ∀ g, S ∘L π g = π g ∘L S)
    (u : UniversalEnvelopingAlgebra ℝ h.lieSubalgebra) (v : h.smoothVectors π) :
    (h.uAction π u ⟨S v, h.isSmoothVector_of_commute π S hS v.2⟩ : E) = S (h.uAction π u v) := by sorry
