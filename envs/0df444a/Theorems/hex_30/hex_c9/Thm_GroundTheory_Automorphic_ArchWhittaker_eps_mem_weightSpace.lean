-- Prove2me | Theorems.hex_30.hex_c9.Thm_GroundTheory_Automorphic_ArchWhittaker_eps_mem_weightSpace
-- name    : GroundTheory.Automorphic.ArchWhittaker.eps_mem_weightSpace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:04.477599+00:00
-- url     : https://prove2.me/theorems/30c9ea19-26d9-59a8-b0af-3fd8a4d183fe
-- title:
--   Arch Whittaker: eps mem weight Space
-- statement:
--   The Arch Whittaker construction uses the eps mem weight Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L141-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L141-L151

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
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
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.eps_mem_weightSpace {j : ℤ} {v : H} (hv : v ∈ weightSpace σ j) :
    σ eps v ∈ weightSpace σ (-j) := by sorry
