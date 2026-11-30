-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.app_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:16:46.284854+00:00
-- url     : https://prove2.me/submissions/18605729-0235-4102-bbd6-898ce1bcfb0b

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') (h : IsGenPt E (genericPoint E)) :
    φ.app (genericPoint E) h = φ.1 := by
  rw [app, ← eq_genEval E (AlgHom.id F _) (by cases genericPoint E <;> rfl) h]
  cases φ.1 <;> rfl
end GroundTheory.Arith.Abelian.Isogeny
