-- Prove2me | Theorems.hex_33.hex_91.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_map_pairMap
-- name    : ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.map_pairMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:55:56.421677+00:00
-- url     : https://prove2.me/theorems/33917d66-fceb-5ba0-8c10-9315a35f72bb
-- title:
--   Omega PQAux: map pair Map
-- statement:
--   The Omega PQAux construction uses the map pair Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L235-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L235-L254

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.map_pairMap (ε : Fin n → Bool) :
    Measure.map (pairMap ε) volume = ENNReal.ofReal ((4 : ℝ) ^ (n * (n - 1) / 2))⁻¹ • volume := by sorry
