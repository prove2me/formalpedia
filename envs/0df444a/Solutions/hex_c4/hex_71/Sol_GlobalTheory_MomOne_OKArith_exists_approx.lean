-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:47.363066+00:00
-- url     : https://prove2.me/submissions/a1295ca7-5496-401a-b5f3-26e751d2d0e7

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
theorem _root_.solution {r : ℤ_[q]} (hr : IsUnit (2 * r - 1)) (A B : ℤ_[q]) (m : ℕ) :
    ∃ u v : ℤ, (q : ℤ_[q]) ^ m ∣ (u + v * r - A) ∧ (q : ℤ_[q]) ^ m ∣ (u + v * (1 - r) - B) := by
  obtain ⟨t, ht⟩ := hr.exists_right_inv
  have hV := PadicInt.appr_spec m ((A - B) * t)
  have hU := PadicInt.appr_spec m (A - (A - B) * t * r)
  rw [Ideal.mem_span_singleton] at hU hV
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hy⟩ := hV
  refine ⟨((A - (A - B) * t * r).appr m : ℕ), (((A - B) * t).appr m : ℕ), ⟨-x - y * r, ?_⟩,
    ⟨-x - y * (1 - r), ?_⟩⟩
  · push_cast
    linear_combination -hx - r * hy
  · push_cast
    linear_combination -hx - (1 - r) * hy - (A - B) * ht
end GlobalTheory.MomOne.OKArith
