-- Prove2me | Theorems.hex_3d.hex_53.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_coordDiv_null_19be9253180e
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_coordDiv_null_19be9253180e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:51:12.337353+00:00
-- url     : https://prove2.me/theorems/3d53a842-99b2-5db5-8a21-1e8c230b22b5
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo coord Div null 19be9253180e: P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo coord Div null 19be9253180e
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo coord Div null 19be9253180e construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo coord Div null 19be9253180e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L25-L36

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_24.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (IsCompatChart)
open GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_coordDiv_null_19be9253180e {n : ℕ} (S : Finset (Fin n)) : volume (coordDiv S) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«SheetChartHolo».«coordDiv_null» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_coordDiv_null_19be9253180e
