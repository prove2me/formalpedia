-- Prove2me | Theorems.hex_1e.hex_bd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gcCondition_of_twoSums
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.gcCondition_of_twoSums
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:29:58.701133+00:00
-- url     : https://prove2.me/theorems/1ebdbd6b-9461-5408-a62e-5c2c89f6ac4d
-- title:
--   Pf: gc Condition of two Sums
-- statement:
--   The Pf construction uses the gc Condition of two Sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TwoSumsCondition.lean#L174-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TwoSumsCondition.lean#L174-L278

import Definitions.hex_04.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
import Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.gcCondition_of_twoSums (hT : TwoSumsCondition p) : RestGc p := by sorry
