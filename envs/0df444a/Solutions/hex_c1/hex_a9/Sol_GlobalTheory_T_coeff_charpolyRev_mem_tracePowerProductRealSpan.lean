-- Prove2me | solution 1 for GlobalTheory.T.coeff_charpolyRev_mem_tracePowerProductRealSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:50:15.668487+00:00
-- url     : https://prove2.me/submissions/f62bce1a-5e12-47dd-8a1d-7cbe44d18e8d

import Mathlib
import Definitions.hex_af.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffCharpolyRevMemTracePowerProductRealSpan
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffCharpolyRevMemTracePowerProductRealSpanStatement
import Theorems.hex_47.hex_db.Thm_GlobalTheory_GoodMetric_ChernSpan_coeff_charpolyRev_mem_trSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} (m : ι → ℕ) (S : Type) [CommRing S] [Algebra ℝ S] (τ : ι) (k : ℕ), (fun A : Mat m S => (Matrix.charpolyRev (-(A τ))).coeff k) ∈ TrSpan m k S := by
  first | exact @GlobalTheory.GoodMetric.ChernSpan.coeff_charpolyRev_mem_trSpan | exact GlobalTheory.GoodMetric.ChernSpan.coeff_charpolyRev_mem_trSpan | (intros; apply GlobalTheory.GoodMetric.ChernSpan.coeff_charpolyRev_mem_trSpan <;> assumption)
end _root_.GlobalTheory.T
