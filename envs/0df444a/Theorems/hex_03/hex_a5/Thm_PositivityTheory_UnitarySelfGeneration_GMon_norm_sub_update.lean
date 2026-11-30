-- Prove2me | Theorems.hex_03.hex_a5.Thm_PositivityTheory_UnitarySelfGeneration_GMon_norm_sub_update
-- name    : PositivityTheory.UnitarySelfGeneration.GMon.norm_sub_update
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:41:56.62125+00:00
-- url     : https://prove2.me/theorems/03a516c1-b012-41db-b9bb-c523fb3305fe
-- title:
--   GMon: norm sub update
-- statement:
--   The GMon construction uses the norm sub update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L37-L42

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
open PositivityTheory.UnitarySelfGeneration.GMon
variable {e : ℕ}

theorem PositivityTheory.UnitarySelfGeneration.GMon.norm_sub_update (z : Fin e → ℂ) (i : Fin e) : ‖z - Function.update z i 0‖ ≤ ‖z i‖ := by sorry
