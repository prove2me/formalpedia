-- Prove2me | Theorems.hex_37.hex_bd.Thm_P2M_ChowFormHeightComparison__CF_stPull_82c93cf4c755
-- name    : P2M_ChowFormHeightComparison__CF_stPull_82c93cf4c755
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:14:58.761603+00:00
-- url     : https://prove2.me/theorems/37bdcdb6-b4ac-52e1-96d0-4457831caafd
-- title:
--   P2 M Chow Form Height Comparison  CF st Pull 82c93cf4c755: P2 M Chow Form Height Comparison  CF st Pull 82c93cf4c755
-- statement:
--   The P2 M Chow Form Height Comparison  CF st Pull 82c93cf4c755 construction uses the P2 M Chow Form Height Comparison  CF st Pull 82c93cf4c755 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L52-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L52-L127

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open PullbackComparison

theorem P2M_ChowFormHeightComparison__CF_stPull_82c93cf4c755 : StPull := by sorry

alias «ChowFormHeightComparison₂».«CF».«stPull» := P2M_ChowFormHeightComparison__CF_stPull_82c93cf4c755
