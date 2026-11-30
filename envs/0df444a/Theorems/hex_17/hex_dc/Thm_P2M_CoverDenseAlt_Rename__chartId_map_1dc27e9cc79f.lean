-- Prove2me | Theorems.hex_17.hex_dc.Thm_P2M_CoverDenseAlt_Rename__chartId_map_1dc27e9cc79f
-- name    : P2M_CoverDenseAlt_Rename__chartId_map_1dc27e9cc79f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:34:14.91304+00:00
-- url     : https://prove2.me/theorems/17dc8d71-7111-5663-8efa-f17519af9f59
-- title:
--   P2 M Cover Dense Alt Rename  chart Id map 1dc27e9cc79f: P2 M Cover Dense Alt Rename  chart Id map 1dc27e9cc79f
-- statement:
--   The P2 M Cover Dense Alt Rename  chart Id map 1dc27e9cc79f construction uses the P2 M Cover Dense Alt Rename  chart Id map 1dc27e9cc79f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L97-L103

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]

theorem P2M_CoverDenseAlt_Rename__chartId_map_1dc27e9cc79f (V : Ideal (MRing ι)) (c : ∀ k, ι k) :
    (chartId V c).map (ren e) = chartId (V.map (ren e)) fun k => e k (c k) := by sorry

alias «CoverDenseAlt».«Rename₂».«chartId_map» := P2M_CoverDenseAlt_Rename__chartId_map_1dc27e9cc79f
