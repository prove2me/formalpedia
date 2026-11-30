-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.conj_el
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:54.798443+00:00
-- url     : https://prove2.me/submissions/7d0e1e85-9914-4de2-9410-48ca74f6ba3e

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Theorems.hex_30.hex_a7.Thm_GlobalTheory_MomOne_OKArith_conj_w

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
namespace GlobalTheory.MomOne.OKArith
theorem _root_.solution (d : ℕ) (u v : ℤ) : conj ((u : ℂ) + (v : ℂ) * wK d) = u + v * (1 - wK d) := by
  simp [conj_w]
end GlobalTheory.MomOne.OKArith
