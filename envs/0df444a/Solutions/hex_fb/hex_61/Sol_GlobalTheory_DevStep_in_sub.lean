-- Prove2me | solution 1 for GlobalTheory.DevStep.in_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:51.098184+00:00
-- url     : https://prove2.me/submissions/df92eee7-3de7-4edd-b047-43edb480948e

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageStepIndependent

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
theorem _root_.solution {B Q σ : Type} [CommRing B] [CommRing Q] [Algebra B Q] {N : Ideal B}
    {f g : MvPowerSeries σ Q} (hf : In N f) (hg : In N g) : In N (f - g) := fun α => by
  obtain ⟨x, hx, hfx⟩ := hf α
  obtain ⟨y, hy, hgy⟩ := hg α
  exact ⟨x - y, N.sub_mem hx hy, by rw [map_sub, map_sub, hfx, hgy]⟩
end GlobalTheory.DevStep
