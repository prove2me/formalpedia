-- Prove2me | Theorems.hex_19.hex_b6.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_algX_comp_f5139ff477c8
-- name    : P2M_ChowFormHeightComparison__CF_PullbackComparison_algX_comp_f5139ff477c8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:42:33.359483+00:00
-- url     : https://prove2.me/theorems/19b6e411-7f01-591b-8e9d-a21625111519
-- title:
--   P2 M Chow Form Height Comparison  CF Pullback Comparison alg X comp f5139ff477c8: P2 M Chow Form Height Comparison  CF Pullback Comparison alg X comp f5139ff477c8
-- statement:
--   The P2 M Chow Form Height Comparison  CF Pullback Comparison alg X comp f5139ff477c8 construction uses the P2 M Chow Form Height Comparison  CF Pullback Comparison alg X comp f5139ff477c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L29-L33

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

theorem P2M_ChowFormHeightComparison__CF_PullbackComparison_algX_comp_f5139ff477c8 {R : Type} [CommRing R] (p : Z ⟶ Sp R) {U : Z.Opens} {V : Y.Opens} (e : V ≤ i ⁻¹ᵁ U) (a : R) :
    algX (i ≫ p) V a = (i.appLE U V e).hom (algX p U a) := by sorry

alias «ChowFormHeightComparison₂».«CF».«PullbackComparison».«algX_comp» := P2M_ChowFormHeightComparison__CF_PullbackComparison_algX_comp_f5139ff477c8
