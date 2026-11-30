-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.ramIdx_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:50:10.223836+00:00
-- url     : https://prove2.me/submissions/368d35f5-60d5-44ca-a3fc-22bf3791b8c2

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Theorems.hex_5b.hex_79.Thm_GroundTheory_Arith_Abelian_eq_of_valuationPoint_pow_eq_pow
import Theorems.hex_24.hex_5e.Thm_GroundTheory_Arith_Abelian_Isogeny_valuationPoint_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') {e : ℕ} (R : E.toAffine.Point)
    (h : ∀ f, valuationPoint E R (φ.comap f) = valuationPoint E' (φ.pointMap R) f ^ e) :
    φ.ramIdx = e :=
  eq_of_valuationPoint_pow_eq_pow (φ.pointMap R) fun f => by rw [← h, valuationPoint_comap]
end GroundTheory.Arith.Abelian.Isogeny
