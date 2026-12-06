-- Prove2me | solution 1 for GlobalTheory.T.tracePowerProductRealSpan_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:01.869275+00:00
-- url     : https://prove2.me/submissions/bc687ec1-b50d-415c-9476-c6d09f277856

import Mathlib
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerProductRealSpanMulMem
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerProductRealSpanMulMemStatement
import Theorems.hex_ea.hex_ed.Thm_GlobalTheory_GoodMetric_ChernSpan_trSpan_mul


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
theorem _root_.solution : ∀ {ι : Type} (m : ι → ℕ) (S : Type) [CommRing S] [Algebra ℝ S] (w w' : ℕ) (f g : Mat m S → S), f ∈ TrSpan m w S → g ∈ TrSpan m w' S → f * g ∈ TrSpan m (w + w') S := by
  first | exact @GlobalTheory.GoodMetric.ChernSpan.trSpan_mul | exact GlobalTheory.GoodMetric.ChernSpan.trSpan_mul | (intros; apply GlobalTheory.GoodMetric.ChernSpan.trSpan_mul <;> assumption)
end _root_.GlobalTheory.T
