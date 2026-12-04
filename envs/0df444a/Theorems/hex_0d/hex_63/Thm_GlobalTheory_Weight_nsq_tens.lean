-- Prove2me | Theorems.hex_0d.hex_63.Thm_GlobalTheory_Weight_nsq_tens
-- name    : GlobalTheory.Weight.nsq_tens
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:41:24.129086+00:00
-- url     : https://prove2.me/theorems/0d63d623-343f-5a03-92a3-06eff1d77799
-- title:
--   Weight: nsq tens
-- statement:
--   The Weight construction uses the nsq tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L436-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L436-L443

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

theorem GlobalTheory.Weight.nsq_tens (ψ : Weight p σ A) {t : A.ι → CxPts p σ → ℂ} (ht : t ∈ fibSec p σ A)
    (hs : s ∈ fibSec p σ B) (y : CxPts p σ) :
    (ψ.tens φ).nsq (secTens t s) y = ψ.nsq t y * φ.nsq s y := by sorry
