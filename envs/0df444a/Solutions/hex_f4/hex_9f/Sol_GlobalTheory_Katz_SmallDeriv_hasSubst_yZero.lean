-- Prove2me | solution 1 for GlobalTheory.Katz.SmallDeriv.hasSubst_yZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:28:42.835908+00:00
-- url     : https://prove2.me/submissions/e63e7fff-ea05-49b4-a621-5c3e7ed0d6e1

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitCoeffOfCoboundarySmall
import Theorems.hex_b9.hex_61.Thm_GlobalTheory_Katz_SmallDeriv_yZero_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.SmallDeriv
variable {O : Type} [CommRing O] {d : ℕ}
namespace GlobalTheory.Katz.SmallDeriv
theorem _root_.solution : HasSubst (yZero (O := O) (d := d)) :=
  hasSubst_of_constantCoeff_zero yZero_const
end GlobalTheory.Katz.SmallDeriv
