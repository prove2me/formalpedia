-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.quad_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:27:44.378397+00:00
-- url     : https://prove2.me/submissions/5a6ecd46-245e-4e14-8889-90c697e06327

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_f5.hex_fd.Thm_GlobalTheory_MomOne_TorsionReduction_quad_le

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
theorem _root_.solution {y b r : K} (h : y ^ 2 + b * y = r) (hb : b ∈ intRing K) (hr : r ∈ intRing K) :
    y ∈ intRing K := by
  have hb' : ‖b‖ ≤ 1 := hb
  have := quad_le (C := 1) h (pow_le_one₀ (norm_nonneg _) hb') hr
  show ‖y‖ ≤ 1
  nlinarith [norm_nonneg y]
end GlobalTheory.MomOne.TorsionReduction
