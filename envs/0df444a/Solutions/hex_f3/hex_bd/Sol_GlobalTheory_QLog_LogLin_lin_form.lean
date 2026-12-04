-- Prove2me | solution 1 for GlobalTheory.QLog.LogLin.lin_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:18:58.491591+00:00
-- url     : https://prove2.me/submissions/eb904396-b47a-410a-9ccf-95b530110492

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_fe.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.LogLin
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
theorem solution (w : Fin d → R) (i : Fin d) :
    lin (∑ j, w j • (X j : MvPowerSeries (Fin d) R)) i = w i := by
  classical
  unfold lin
  simp [coeff_X, Finsupp.single_left_inj]
