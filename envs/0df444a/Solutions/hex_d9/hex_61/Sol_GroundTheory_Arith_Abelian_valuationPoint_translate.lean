-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationPoint_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:13:20.985744+00:00
-- url     : https://prove2.me/submissions/ec445359-0d3e-4802-a291-f283485cdd12

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Theorems.hex_f5.hex_3b.Thm_GroundTheory_Arith_Abelian_translate_translate
import Theorems.hex_9a.hex_a9.Thm_GroundTheory_Arith_Abelian_valuationInfty_translate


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
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (P R : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    valuationPoint W P (translate W R f) = valuationPoint W (P + R) f := by
  rw [← valuationInfty_translate, ← valuationInfty_translate, translate_translate]
end GroundTheory.Arith.Abelian
