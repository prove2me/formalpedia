-- Prove2me | Theorems.hex_13.hex_ef.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_eval_appLE_7de5349f115c
-- name    : P2M_ChowFormHeightComparison__CF_PullbackComparison_eval_appLE_7de5349f115c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:42:18.563641+00:00
-- url     : https://prove2.me/theorems/13ef0c64-df3a-5765-b3bf-669217490c7e
-- title:
--   P2 M Chow Form Height Comparison  CF Pullback Comparison eval app LE 7de5349f115c: P2 M Chow Form Height Comparison  CF Pullback Comparison eval app LE 7de5349f115c
-- statement:
--   The P2 M Chow Form Height Comparison  CF Pullback Comparison eval app LE 7de5349f115c construction uses the P2 M Chow Form Height Comparison  CF Pullback Comparison eval app LE 7de5349f115c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L41-L46

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open ChowFormHeightComparison₂.CF.PullbackComparison
variable {Y Z : Scheme.{0}} (i : Y ⟶ Z)

theorem P2M_ChowFormHeightComparison__CF_PullbackComparison_eval_appLE_7de5349f115c {U : Z.Opens} {V : Y.Opens} (e : V ≤ i ⁻¹ᵁ U) (y : Y) (hy : y ∈ V) (a : Γ(Z, U)) :
    (Y.evaluation V y hy).hom ((i.appLE U V e).hom a) =
      (i.residueFieldMap y).hom ((Z.evaluation U (i y) (e hy)).hom a) := by sorry

alias «ChowFormHeightComparison₂».«CF».«PullbackComparison».«eval_appLE» := P2M_ChowFormHeightComparison__CF_PullbackComparison_eval_appLE_7de5349f115c
