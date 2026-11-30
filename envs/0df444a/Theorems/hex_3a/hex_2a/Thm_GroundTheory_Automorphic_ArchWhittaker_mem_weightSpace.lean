-- Prove2me | Theorems.hex_3a.hex_2a.Thm_GroundTheory_Automorphic_ArchWhittaker_mem_weightSpace
-- name    : GroundTheory.Automorphic.ArchWhittaker.mem_weightSpace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:10.40637+00:00
-- url     : https://prove2.me/theorems/3a2ab546-0c2b-51e4-bfa8-ee62a869bca6
-- title:
--   Arch Whittaker: mem weight Space
-- statement:
--   The Arch Whittaker construction uses the mem weight Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L54-L55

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
open Matrix NormedSpace Complex MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator Real InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.mem_weightSpace {j : ℤ} {v : H} :
    v ∈ weightSpace σ j ↔ ∀ θ : ℝ, σ (kMat θ) v = chi j θ • v := by sorry
