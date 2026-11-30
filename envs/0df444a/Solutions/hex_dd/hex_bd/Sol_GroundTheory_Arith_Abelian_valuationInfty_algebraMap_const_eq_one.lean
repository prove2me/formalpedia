-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationInfty_algebraMap_const_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:19:59.799783+00:00
-- url     : https://prove2.me/submissions/8cbe1076-4ec8-4d2b-82b6-dbb129641988

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Theorems.hex_6d.hex_c2.Thm_GroundTheory_Arith_Abelian_ordInfty_algebraMap_const
import Theorems.hex_6e.hex_f3.Thm_GroundTheory_Arith_Abelian_valuationInfty_eq_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [IsAlgClosed F]
omit [DecidableEq F] [IsAlgClosed F] [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {c : F} (hc : c ≠ 0) :
    valuationInfty W (algebraMap F W.toAffine.FunctionField c) = 1 := by
  rw [valuationInfty_eq_exp W ((map_ne_zero_iff _ (algebraMap F _).injective).mpr hc),
    ordInfty_algebraMap_const W hc, neg_zero, exp_zero]
end GroundTheory.Arith.Abelian
