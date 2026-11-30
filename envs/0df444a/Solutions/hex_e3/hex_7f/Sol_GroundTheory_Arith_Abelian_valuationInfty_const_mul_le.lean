-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationInfty_const_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:58:44.803046+00:00
-- url     : https://prove2.me/submissions/e1817efa-443a-4907-8a38-9553aebae093

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_53.hex_de.Thm_GroundTheory_Arith_Abelian_valuationInfty_const_le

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
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
variable [W.IsElliptic]
variable [IsAlgClosed F]
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))
omit [DecidableEq F] [IsAlgClosed F] [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (c : F) {t : W.toAffine.FunctionField} {g : ℤᵐ⁰}
    (ht : valuationInfty W t ≤ g) : valuationInfty W (ι c * t) ≤ g := by
  rw [Valuation.map_mul]
  calc _ ≤ 1 * valuationInfty W t := mul_le_mul_left (valuationInfty_const_le W c) _
    _ ≤ g := by rw [one_mul]; exact ht
end GroundTheory.Arith.Abelian
