-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.homDual_toHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:33:19.067851+00:00
-- url     : https://prove2.me/submissions/de5d8fe4-adeb-4481-9e31-359668220391

import Mathlib
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil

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
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (φ : Isogeny E E') : homDual φ.toHom = φ.dual.toHom := homDualFun_toHom φ
end GroundTheory.Arith.Abelian
