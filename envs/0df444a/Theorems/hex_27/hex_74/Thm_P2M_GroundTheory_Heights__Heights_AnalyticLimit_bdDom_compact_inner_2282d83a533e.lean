-- Prove2me | Theorems.hex_27.hex_74.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_bdDom_compact_inner_2282d83a533e
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_bdDom_compact_inner_2282d83a533e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:41.809015+00:00
-- url     : https://prove2.me/theorems/27741e7a-ba02-5e3b-b414-7c6ede7f7584
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit bd Dom compact inner 2282d83a533e: P2 M Ground Theory Heights  Heights Analytic Limit bd Dom compact inner 2282d83a533e
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit bd Dom compact inner 2282d83a533e construction uses the P2 M Ground Theory Heights  Heights Analytic Limit bd Dom compact inner 2282d83a533e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBddOnInner.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBddOnInner.lean#L9-L27

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_7c.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PBddOnInner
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
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_bdDom_compact_inner_2282d83a533e {D : ℕ} {X : Type} [TopologicalSpace X] {A : ReciprocityTheory.AnForm.M.FinHolAtlas D X}
    (R : RegChartData A) (j : Fin R.n) :
    IsCompact ((R.ψ j).symm '' closure (R.W'' j)) ∧
      (R.ψ j).symm '' closure (R.W'' j) ⊆ bdDom R j ∧
      R.V'' j ⊆ (R.ψ j).symm '' closure (R.W'' j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«bdDom_compact_inner» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_bdDom_compact_inner_2282d83a533e
