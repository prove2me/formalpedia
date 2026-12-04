-- Prove2me | solution 1 for GlobalTheory.DevStep.mul_mem_coeffIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:25:10.789646+00:00
-- url     : https://prove2.me/submissions/b344925e-8b92-4e5e-90ba-2b8ef02c9a13

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageStepIndependent
import Theorems.hex_80.hex_cb.Thm_GlobalTheory_DevStep_mem_coeffIdeal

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
open GlobalTheory GlobalTheory.DevStep
namespace GlobalTheory.DevStep
theorem _root_.solution {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {N : Ideal B}
    {r : B} (hr : r ∈ N) {q : Q} (hq : q ∈ coeffIdeal (⊤ : Ideal B)) :
    algebraMap B Q r * q ∈ coeffIdeal N := by
  obtain ⟨y, -, rfl⟩ := mem_coeffIdeal.1 hq
  exact mem_coeffIdeal.2 ⟨r * y, N.mul_mem_right _ hr, (map_mul _ _ _).symm⟩
end GlobalTheory.DevStep
