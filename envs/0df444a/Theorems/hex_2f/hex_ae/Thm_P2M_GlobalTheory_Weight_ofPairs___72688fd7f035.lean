-- Prove2me | Theorems.hex_2f.hex_ae.Thm_P2M_GlobalTheory_Weight_ofPairs___72688fd7f035
-- name    : P2M_GlobalTheory_Weight_ofPairs___72688fd7f035
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:40:42.266823+00:00
-- url     : https://prove2.me/theorems/2fae802a-0b97-5ef3-9329-6b46a8378809
-- title:
--   P2 M Global Theory Weight of Pairs   72688fd7f035: P2 M Global Theory Weight of Pairs   72688fd7f035
-- statement:
--   The P2 M Global Theory Weight of Pairs   72688fd7f035 construction uses the P2 M Global Theory Weight of Pairs   72688fd7f035 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L489-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L489-L495

import Mathlib
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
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
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff TensorProduct
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ}
open CxPts
open GlobalTheory.Weight
variable {A B : LB Y} (φ : Weight p σ B) {y : CxPts p σ} {s : B.ι → CxPts p σ → ℂ}

theorem P2M_GlobalTheory_Weight_ofPairs___72688fd7f035 {hA : A.IsLB} {hB : B.IsLB} {ψ : A.ι → B.ι → CxPts p σ → ℝ} {h} {a : A.ι}
    {b : B.ι} (ha : y ∈ ptsIn p σ (A.U a)) (hb : y ∈ ptsIn p σ (B.U b)) :
    (ofPairs hA hB ψ h).φ a y = ψ a b y := by sorry

alias «GlobalTheory».«Weight».«ofPairs_φ» := P2M_GlobalTheory_Weight_ofPairs___72688fd7f035
