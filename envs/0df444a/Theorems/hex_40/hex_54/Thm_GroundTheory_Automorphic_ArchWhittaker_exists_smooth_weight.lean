-- Prove2me | Theorems.hex_40.hex_54.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_smooth_weight
-- name    : GroundTheory.Automorphic.ArchWhittaker.exists_smooth_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:50:58.877665+00:00
-- url     : https://prove2.me/theorems/40545daf-181b-4b78-b4eb-98323628293b
-- title:
--   Arch Whittaker: exists smooth weight
-- statement:
--   The Arch Whittaker construction uses the exists smooth weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L311-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L311-L320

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

theorem GroundTheory.Automorphic.ArchWhittaker.exists_smooth_weight {j : ℤ} {x : H} (hx : x ∈ weightSpace σ j) (hx0 : x ≠ 0) :
    ∃ v ∈ weightSpace σ j, v ≠ 0 ∧ hGL2.IsSmoothVector (BanachRep.ofUnitary σ) v := by sorry
