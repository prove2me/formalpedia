-- Prove2me | Theorems.hex_15.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_jm_ext_pos
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA.jm_ext_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:02:42.544213+00:00
-- url     : https://prove2.me/theorems/15a7bc61-f956-5dac-9f85-e04c056e6699
-- title:
--   Transport Int A: jm ext pos
-- statement:
--   The Transport Int A construction uses the jm ext pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L31-L35

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA.jm_ext_pos {n : ℕ} (ε : Fin n → Bool) (v : {i // ε i = true} → ℂ) :
    Formalism.REAL.Jm ε *ᵥ extL (fun i => ε i = true) v = extL (fun i => ε i = true) v := by sorry
