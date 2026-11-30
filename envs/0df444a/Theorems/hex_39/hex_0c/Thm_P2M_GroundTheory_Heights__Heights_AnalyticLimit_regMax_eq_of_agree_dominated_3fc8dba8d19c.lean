-- Prove2me | Theorems.hex_39.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_regMax_eq_of_agree_dominated_3fc8dba8d19c
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_regMax_eq_of_agree_dominated_3fc8dba8d19c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:10.984+00:00
-- url     : https://prove2.me/theorems/390cd0d5-8bd5-5246-8b80-410103cb9286
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit reg Max eq of agree dominated 3fc8dba8d19c: P2 M Ground Theory Heights  Heights Analytic Limit reg Max eq of agree dominated 3fc8dba8d19c
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit reg Max eq of agree dominated 3fc8dba8d19c construction uses the P2 M Ground Theory Heights  Heights Analytic Limit reg Max eq of agree dominated 3fc8dba8d19c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGluedLocal.lean#L13-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGluedLocal.lean#L13-L62

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_13.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGluedLocal
import Theorems.hex_85.hex_5f.Thm_ReciprocityTheory_AnForm_A_regMax_update

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax regMax_update)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errorWithLinear)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_regMax_eq_of_agree_dominated_3fc8dba8d19c {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {e : ℝ} (he : 0 ≤ e) (J : Finset ι) (u v : ι → ℝ)
    (hJ : ∀ j ∈ J, u j = v j)
    (hu : ∀ j ∉ J, ∃ k ∈ J, u j + e ≤ u k)
    (hv : ∀ j ∉ J, ∃ k ∈ J, v j + e ≤ v k) :
    regMax e u = regMax e v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«regMax_eq_of_agree_dominated» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_regMax_eq_of_agree_dominated_3fc8dba8d19c
