-- Prove2me | Theorems.hex_00.hex_01.Thm_GroundTheory_Automorphic_GL2ProductCompleteness_isIrreducible_repW
-- name    : GroundTheory.Automorphic.GL2ProductCompleteness.isIrreducible_repW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:11.872348+00:00
-- url     : https://prove2.me/theorems/000103c4-d223-5fea-8bd4-7b44b92c3a98
-- title:
--   GL2 Product Completeness: is Irreducible rep W
-- statement:
--   The GL2 Product Completeness construction uses the is Irreducible rep W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2ProductCompleteness/EqSmulOfMemWindowOrbitClosure.lean#L396-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2ProductCompleteness/EqSmulOfMemWindowOrbitClosure.lean#L396-L459

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c0.hex_1f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2ProductCompleteness_EqSmulOfMemWindowOrbitClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate ComplexStarModule
open Set Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2ProductCompleteness
set_option linter.unusedSectionVars false
variable {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G] [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (τ : UnitaryRep G V) (ι₁ : G₁ →* G) (ι₂ : G₂ →* G)
variable (D : Submodule ℂ V) [CompleteSpace D]
variable {τ ι₁ ι₂ D}
variable {v : V}

theorem GroundTheory.Automorphic.GL2ProductCompleteness.isIrreducible_repW (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1)
    (hι₁ : Continuous ι₁) : (repW τ ι₁ hι₁ v).IsIrreducible := by sorry
