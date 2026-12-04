-- Prove2me | solution 1 for GlobalTheory.QLog.div_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:46.413672+00:00
-- url     : https://prove2.me/submissions/bbfd965c-f248-43ed-9787-f3731b5e03e0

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
theorem _root_.solution (p : B) {c : Q} (hc : c * algebraMap B Q p = 1) {q : Q}
    (h : ∃ b ∈ Ideal.span {p}, q = algebraMap B Q b) : ∃ b ∈ (⊤ : Ideal B), c * q = algebraMap B Q b := by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton'.1 hb
  refine ⟨b', Submodule.mem_top, ?_⟩
  rw [e, map_mul, ← mul_assoc, mul_comm c, mul_assoc, hc, mul_one]
end GlobalTheory.QLog
