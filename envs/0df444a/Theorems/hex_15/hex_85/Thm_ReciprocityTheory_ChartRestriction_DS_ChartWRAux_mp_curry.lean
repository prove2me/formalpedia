-- Prove2me | Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_mp_curry
-- name    : ReciprocityTheory.ChartRestriction.DS.ChartWRAux.mp_curry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:55.856134+00:00
-- url     : https://prove2.me/theorems/1585c839-f636-50cc-b4e6-a95d2d9208c4
-- title:
--   Chart WRAux: mp curry
-- statement:
--   The Chart WRAux construction uses the mp curry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/ChartWRA.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/ChartWRA.lean#L12-L14

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_6e.hex_0a.Def_Lemmata_CurryModusPonens_CurryMp
import Definitions.hex_78.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ChartWRA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.ChartWRAux

theorem ReciprocityTheory.ChartRestriction.DS.ChartWRAux.mp_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (Function.curry : (ι × κ → ℂ) → ι → κ → ℂ) volume volume := by sorry
