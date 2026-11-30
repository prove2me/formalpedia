-- Prove2me | Theorems.hex_0c.hex_8e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivEnd_smoothOp
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.derivEnd_smoothOp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:31:34.775549+00:00
-- url     : https://prove2.me/theorems/0c8e8b56-6cc3-45af-8545-a6761676de55
-- title:
--   Is Exp Lie Algebra: deriv End smooth Op
-- statement:
--   The Is Exp Lie Algebra construction uses the deriv End smooth Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/SmoothVectors.lean#L363-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/SmoothVectors.lean#L363-L366

import Mathlib
import Definitions.hex_60.hex_93.Def_GroundTheory_AutomorphicForms_GKModules_LieAlgebra
import Definitions.hex_5b.hex_4c.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_IsInvariantIffCommuteStarProjection
import Definitions.hex_51.hex_1a.Def_GroundTheory_AutomorphicForms_GKModules_SmoothVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open NormedSpace Set Filter Topology
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.derivEnd_smoothOp (g : G) (X : 𝔤) :
    h.derivEnd π (h.Ad g X) ∘ₗ h.smoothOp π g = h.smoothOp π g ∘ₗ h.derivEnd π X := by sorry
