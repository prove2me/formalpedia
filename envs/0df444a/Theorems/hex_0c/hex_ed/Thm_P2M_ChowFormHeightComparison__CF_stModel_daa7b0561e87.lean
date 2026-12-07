-- Prove2me | Theorems.hex_0c.hex_ed.Thm_P2M_ChowFormHeightComparison__CF_stModel_daa7b0561e87
-- name    : P2M_ChowFormHeightComparison__CF_stModel_daa7b0561e87
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:12:48.277483+00:00
-- url     : https://prove2.me/theorems/0ced211c-e9d9-5c0b-a24f-dfc8c5aecd17
-- title:
--   P2 M Chow Form Height Comparison  CF st Model daa7b0561e87: P2 M Chow Form Height Comparison  CF st Model daa7b0561e87
-- statement:
--   The P2 M Chow Form Height Comparison  CF st Model daa7b0561e87 construction uses the P2 M Chow Form Height Comparison  CF st Model daa7b0561e87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DescEval.lean#L77-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DescEval.lean#L77-L110

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
import Definitions.hex_c5.hex_5b.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DescEval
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
open GlobalTheory.ZH GlobalTheory.ZH.RatModel GlobalTheory.Points
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open ModelEmbedding
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem P2M_ChowFormHeightComparison__CF_stModel_daa7b0561e87 : StModel := by sorry

alias «ChowFormHeightComparison₂».«CF».«stModel» := P2M_ChowFormHeightComparison__CF_stModel_daa7b0561e87
