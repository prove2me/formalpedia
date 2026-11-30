-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.quad_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:13:13.581243+00:00
-- url     : https://prove2.me/submissions/bc96c4aa-f9de-4bd7-84a1-201547ee3c31

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_a3.hex_2b.Thm_GlobalTheory_TorsionIntegral_norm_add_eq_of_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.MomOne.TorsionReduction
theorem _root_.solution {y b r : K} {C : ℝ} (h : y ^ 2 + b * y = r) (hb : ‖b‖ ^ 2 ≤ C) (hr : ‖r‖ ≤ C) :
    ‖y‖ ^ 2 ≤ C := by
  rcases le_or_gt ‖y‖ ‖b‖ with hy | hy
  · exact (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans hb
  · have : ‖r‖ = ‖y‖ ^ 2 := by
      rw [← h, show y ^ 2 + b * y = y * (y + b) by ring, norm_mul, norm_add_eq_of_lt hy, sq]
    exact this ▸ hr
end GlobalTheory.MomOne.TorsionReduction
