-- Prove2me | solution 1 for GlobalTheory.QLog.LogLin.map_threeGroupsFirstVariables
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:48:10.245581+00:00
-- url     : https://prove2.me/submissions/617b9f80-7175-44c3-af63-9e3059a817e7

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
theorem solution (h : R →+* S) : (fun i => map h (x1 (R := R) (d := d) i)) = x1 := by
  funext i; simp [x1]
