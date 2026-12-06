-- Prove2me | solution 2 for GlobalTheory.Weight.exists_isSmooth_of_isProjOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:26.258904+00:00
-- url     : https://prove2.me/submissions/6c075717-7aea-4b42-9a1f-563949a22a5c

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_26.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightFamilyExistsOfWeightsT2
import Theorems.hex_32.hex_87.Thm_GlobalTheory_CxPts_secondCountableTopology_of_isProjOver
import Theorems.hex_b0.hex_08.Thm_GlobalTheory_CxPts_t2Space_cxPts_of_isProjOver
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff Manifold
open GlobalTheory
open CxPts
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.Weight
namespace GlobalTheory.Weight
theorem _root_.solution (h : IsProjOver p) (R : AnRead p σ D) (B : LB Y)
    (hB : B.IsLB) : ∃ φ : Weight p σ B, φ.IsSmooth R :=
  have := t2Space_cxPts_of_isProjOver σ h
  have := secondCountableTopology_of_isProjOver σ h
  exists_smooth_weight_of_t2 R B hB
end GlobalTheory.Weight
