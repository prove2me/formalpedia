-- Prove2me | solution 1 for GlobalTheory.QLog.in_span_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:56.329028+00:00
-- url     : https://prove2.me/submissions/fa47769f-5a3a-459c-bf37-3a2fd1876cc6

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogLiftPdivGroupFrameStatement
import Definitions.hex_19.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusMatrixQuasiLogarithmBasis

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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type} {d : ℕ}
namespace GlobalTheory.QLog
theorem _root_.solution (p : B) {f : MvPowerSeries σ Q} (hf : In (⊤ : Ideal B) f) :
    In (Ideal.span {p}) (algebraMap B Q p • f) := fun α => by
  obtain ⟨b, -, e⟩ := hf α
  refine ⟨b * p, Ideal.mem_span_singleton'.2 ⟨b, rfl⟩, ?_⟩
  rw [coeff_smul, e, ← map_mul, mul_comm]
end GlobalTheory.QLog
