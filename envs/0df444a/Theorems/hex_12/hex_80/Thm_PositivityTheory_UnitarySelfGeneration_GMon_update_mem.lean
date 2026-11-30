-- Prove2me | Theorems.hex_12.hex_80.Thm_PositivityTheory_UnitarySelfGeneration_GMon_update_mem
-- name    : PositivityTheory.UnitarySelfGeneration.GMon.update_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:23:03.613996+00:00
-- url     : https://prove2.me/theorems/12801597-2161-470b-b5df-74732357b533
-- title:
--   GMon: update mem
-- statement:
--   The GMon construction uses the update mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L12-L19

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

theorem PositivityTheory.UnitarySelfGeneration.GMon.update_mem {r : ℝ} {z : Fin e → ℂ} (hz : z ∈ ball (0 : Fin e → ℂ) r) (i : Fin e) {t : ℂ}
    (ht : ‖t‖ < r) : Function.update z i t ∈ ball (0 : Fin e → ℂ) r := by sorry
