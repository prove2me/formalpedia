-- Prove2me | Theorems.hex_20.hex_1a.Thm_GlobalTheory_TwistTop_Refines_logNorm
-- name    : GlobalTheory.TwistTop.Refines.logNorm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:03:49.476188+00:00
-- url     : https://prove2.me/theorems/201ae45c-8852-568a-972e-db39e5715871
-- title:
--   Refines: log Norm
-- statement:
--   The Refines construction uses the log Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderEqGenericPoint.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderEqGenericPoint.lean#L102-L105

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ChartGlue GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TwistTop
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k}
variable {N L T T' : HermLB p} {π : N.B.ι → L.B.ι} {s s' : (k →+* ℂ) → ℝ}
variable [IsIntegral X] {r : L.B.ι → X.functionFieldˣ}

theorem GlobalTheory.TwistTop.Refines.logNorm (h : Refines N L π 0) (hr : IsRatSec L.B r) {σ : k →+* ℂ} {y : CxPts p σ}
    (hy : y ∈ offSupp p σ (L.div hr)) : logNorm (N.φ σ) (fun c => r (π c)) y = logNorm (L.φ σ) r y := by sorry
