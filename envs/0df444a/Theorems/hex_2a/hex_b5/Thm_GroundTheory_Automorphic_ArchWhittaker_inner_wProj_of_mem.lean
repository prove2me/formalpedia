-- Prove2me | Theorems.hex_2a.hex_b5.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_wProj_of_mem
-- name    : GroundTheory.Automorphic.ArchWhittaker.inner_wProj_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:48:10.482946+00:00
-- url     : https://prove2.me/theorems/2ab597ea-c9e7-593a-bd01-fa0ed1b47e7f
-- title:
--   Arch Whittaker: inner w Proj of mem
-- statement:
--   The Arch Whittaker construction uses the inner w Proj of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/MultOne.lean#L169-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/MultOne.lean#L169-L177

import Mathlib
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ComplexConjugate ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.inner_wProj_of_mem {j : ℤ} {y : H} (hy : y ∈ weightSpace σ j) (u : H) :
    ⟪y, wProj σ j u⟫_ℂ = ⟪y, u⟫_ℂ := by sorry
