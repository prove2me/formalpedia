-- Prove2me | Theorems.hex_20.hex_d8.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_resG_appLE_0b2108bba03f
-- name    : P2M_ChowFormHeightComparison__CF_PullbackComparison_resG_appLE_0b2108bba03f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:42:04.309023+00:00
-- url     : https://prove2.me/theorems/20d8d871-17f1-5fa3-85b8-2380365114dd
-- title:
--   P2 M Chow Form Height Comparison  CF Pullback Comparison res G app LE 0b2108bba03f: P2 M Chow Form Height Comparison  CF Pullback Comparison res G app LE 0b2108bba03f
-- statement:
--   The P2 M Chow Form Height Comparison  CF Pullback Comparison res G app LE 0b2108bba03f construction uses the P2 M Chow Form Height Comparison  CF Pullback Comparison res G app LE 0b2108bba03f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L19-L22

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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

theorem P2M_ChowFormHeightComparison__CF_PullbackComparison_resG_appLE_0b2108bba03f {U : Z.Opens} {V V' : Y.Opens} (e : V ≤ i ⁻¹ᵁ U) (h : V' ≤ V) (a : Γ(Z, U)) :
    resG Y h ((i.appLE U V e).hom a) = (i.appLE U V' (h.trans e)).hom a := by sorry

alias «ChowFormHeightComparison₂».«CF».«PullbackComparison».«resG_appLE» := P2M_ChowFormHeightComparison__CF_PullbackComparison_resG_appLE_0b2108bba03f
