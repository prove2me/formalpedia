-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_PullbackComparison_appLE_resG_e99ba0a3c342
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:53:50.546048+00:00
-- url     : https://prove2.me/submissions/084ebf7c-a0f1-4c9b-8e4e-9fc4d3e818d9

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
namespace ChowFormHeightComparison₂.CF.PullbackComparison
theorem _root_.solution {U U' : Z.Opens} {V : Y.Opens} (e : V ≤ i ⁻¹ᵁ U') (h : U' ≤ U) (e' : V ≤ i ⁻¹ᵁ U) (a : Γ(Z, U)) :
    (i.appLE U' V e).hom (resG Z h a) = (i.appLE U V e').hom a := by
  rw [← Scheme.Hom.map_appLE i e (homOfLE h).op]
  rfl
end ChowFormHeightComparison₂.CF.PullbackComparison
