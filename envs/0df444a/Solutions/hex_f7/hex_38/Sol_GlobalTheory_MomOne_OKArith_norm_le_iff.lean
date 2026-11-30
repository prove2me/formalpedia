-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.norm_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:57:43.502447+00:00
-- url     : https://prove2.me/submissions/00f71ffd-dc7a-40ea-ac13-410b2dcd1596

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Theorems.hex_03.hex_ff.Thm_GlobalTheory_MomOne_OKArith_norm_zc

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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith
variable {q : ℕ} [hq : Fact q.Prime]
namespace GlobalTheory.MomOne.OKArith
theorem _root_.solution (a : ℤ_[q]) (n : ℕ) :
    ‖zcHom q a‖ ≤ (q : ℝ) ^ (-(n : ℤ)) ↔ (q : ℤ_[q]) ^ n ∣ a := by
  rw [norm_zc, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
end GlobalTheory.MomOne.OKArith
