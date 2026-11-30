-- Prove2me | Theorems.hex_1b.hex_8c.Thm_P2M_CoverDenseAlt_Rename__degC_map_20d9d0f47bef
-- name    : P2M_CoverDenseAlt_Rename__degC_map_20d9d0f47bef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:54:08.860048+00:00
-- url     : https://prove2.me/theorems/1b8cc1d6-1cbb-5674-95d7-327198bf2d54
-- title:
--   P2 M Cover Dense Alt Rename  deg C map 20d9d0f47bef: P2 M Cover Dense Alt Rename  deg C map 20d9d0f47bef
-- statement:
--   The P2 M Cover Dense Alt Rename  deg C map 20d9d0f47bef construction uses the P2 M Cover Dense Alt Rename  deg C map 20d9d0f47bef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L180-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L180-L181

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

theorem P2M_CoverDenseAlt_Rename__degC_map_20d9d0f47bef (V : Ideal (MRing ι)) : degC (V.map (ren e)) = degC V := by sorry

alias «CoverDenseAlt».«Rename₂».«degC_map» := P2M_CoverDenseAlt_Rename__degC_map_20d9d0f47bef
