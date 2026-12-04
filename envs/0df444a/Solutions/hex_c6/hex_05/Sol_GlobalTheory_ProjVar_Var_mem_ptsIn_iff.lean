-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.mem_ptsIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:12:33.459965+00:00
-- url     : https://prove2.me/submissions/4136529d-da1d-4337-8281-13d43282afa4

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped TensorProduct
open GlobalTheory GlobalTheory.ProjVar
variable {F : Type} [Field F]
open GlobalTheory.ProjVar.Var
variable (Y : Var F) (σ : F →+* ℂ)
variable {Y σ}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {y : Y.pts σ} {U : Y.X.Opens} : y ∈ ptsIn Y.str σ U ↔ base y ∈ U :=
  CxPts.mem_ptsIn
end GlobalTheory.ProjVar.Var
