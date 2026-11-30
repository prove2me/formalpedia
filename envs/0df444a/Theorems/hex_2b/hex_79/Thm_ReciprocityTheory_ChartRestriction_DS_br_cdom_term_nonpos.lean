-- Prove2me | Theorems.hex_2b.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_br_cdom_term_nonpos
-- name    : ReciprocityTheory.ChartRestriction.DS.br_cdom_term_nonpos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:29:27.584157+00:00
-- url     : https://prove2.me/theorems/2b79846b-06e7-5c70-bf83-66c8793e9f1b
-- title:
--   DS: br cdom term nonpos
-- statement:
--   The DS construction uses the br cdom term nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/Bridge.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/Bridge.lean#L54-L62

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_d3.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_IteratedDerivOrbit
import Definitions.hex_99.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_InKRealSmul
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.br_cdom_term_nonpos (ε : Fin n → Bool) (c : Fin n → Fin n → ℕ)
    (hc : ∀ a b, c a b ≠ 0 → a < b ∧ ε a = ε b) (a b : Fin n) :
    (c a b : ℝ) * ((a : ℕ) - (b : ℕ) : ℝ) ≤ 0 := by sorry
