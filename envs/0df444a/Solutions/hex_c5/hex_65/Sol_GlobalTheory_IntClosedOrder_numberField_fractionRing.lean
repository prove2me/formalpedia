-- Prove2me | solution 1 for GlobalTheory.IntClosedOrder.numberField_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:40.857826+00:00
-- url     : https://prove2.me/submissions/866f325f-5147-443c-9132-4cbb3a2cefc1

import Mathlib
import Definitions.hex_1c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedFiniteDedekindClassFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntClosedOrder
namespace GlobalTheory.IntClosedOrder
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    [Module.Finite ℤ A] : NumberField (FractionRing A) := by
  haveI : @IsScalarTower ℤ ℚ (FractionRing A) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [eq_intCast (algebraMap ℤ ℚ), map_intCast, eq_intCast])
  haveI : FiniteDimensional ℚ (FractionRing A) :=
    Module.Finite.of_isLocalization ℤ A (nonZeroDivisors ℤ)
  exact {}
end GlobalTheory.IntClosedOrder
