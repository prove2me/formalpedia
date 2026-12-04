-- Prove2me | solution 1 for GlobalTheory.Weight.IsSmooth.isPosPot_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:50:04.252574+00:00
-- url     : https://prove2.me/submissions/f9d3bc65-d1bc-47a7-8312-427e627c86af

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Theorems.hex_e6.hex_6d.Thm_GlobalTheory_Weight_IsSmooth_levi_locPot
import Theorems.hex_45.hex_56.Thm_GlobalTheory_Weight_IsSmooth_leviV_eq_locPot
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
open ReciprocityTheory.L2DbarEstimates (V leviV)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
open GlobalTheory
open CxPts
open FinChart
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.Weight
open AnRead
variable {R : AnRead p σ D} {A : FinHolAtlas D (CxPts p σ)} {B B' : LB Y}
variable {φ : Weight p σ B}
namespace GlobalTheory.Weight
namespace IsSmooth
theorem _root_.solution (h : φ.IsSmooth R) (hA : IsAlgAtlas A) :
    IsPosPot A φ.locPot ↔ φ.StrictPos R := by
  refine ⟨fun H i c y hy ξ h0 => ?_, fun H x j z hz w h0 => ?_⟩
  · obtain ⟨j, z, hz, w, hw, e⟩ := h.leviV_eq_locPot hA hy ξ
    exact e ▸ mul_pos two_pos (H y j z hz w (hw h0))
  · obtain ⟨i, c, y, hy, ξ, hξ, e⟩ := h.levi_locPot hA hz w
    exact e ▸ half_pos (H i c y hy ξ (hξ h0))
end IsSmooth
end GlobalTheory.Weight
