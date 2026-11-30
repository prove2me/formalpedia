-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:42.965796+00:00
-- url     : https://prove2.me/submissions/617234bb-e480-4bcb-9631-57e836dad158

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime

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
theorem _root_.solution {d : ℕ} (hs : Split d q) : ¬ q ∣ d := by
  rcases hs with ⟨rfl, h⟩ | ⟨_, h⟩
  · omega
  · intro hd
    have : jacobiSym (-(d : ℤ)) q = 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
      simp [(ZMod.natCast_eq_zero_iff d q).2 hd]
    omega
end GlobalTheory.MomOne.OKArith
