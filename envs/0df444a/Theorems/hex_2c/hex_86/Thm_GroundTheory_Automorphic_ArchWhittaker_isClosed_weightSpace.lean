-- Prove2me | Theorems.hex_2c.hex_86.Thm_GroundTheory_Automorphic_ArchWhittaker_isClosed_weightSpace
-- name    : GroundTheory.Automorphic.ArchWhittaker.isClosed_weightSpace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:44:37.850397+00:00
-- url     : https://prove2.me/theorems/2c86dfc2-e193-5a10-a63d-6bbec21ccf95
-- title:
--   Arch Whittaker: is Closed weight Space
-- statement:
--   The Arch Whittaker construction uses the is Closed weight Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L57-L61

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

theorem GroundTheory.Automorphic.ArchWhittaker.isClosed_weightSpace (j : ℤ) : IsClosed (weightSpace σ j : Set H) := by sorry
