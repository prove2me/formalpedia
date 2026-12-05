-- Prove2me | solution 1 for GlobalTheory.QLog.Conv.IntD.ofQL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:22:48.550088+00:00
-- url     : https://prove2.me/submissions/a571b380-8264-4b35-9957-2796dcb58a2f

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_c5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLinearZeroCoboundaryZeroFractionsStatement
import Definitions.hex_3b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCoboundarySwapPullbackCommute
import Definitions.hex_c5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmGenerationOfDivisionStepPadic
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
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Conv
variable {O E : Type} [CommRing O] [CommRing E] [Algebra O E] {d : ℕ}
variable {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O}
theorem solution {g : MvPowerSeries (Fin d) E} (hg : QL μ ⊤ g) : IntD μ g := by
  exact ⟨fun i => (hg.2.1 i).imp fun _ hb => hb.2, hg.2.2⟩
