-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.comp_mulIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:07:42.751301+00:00
-- url     : https://prove2.me/submissions/bbd8716e-db13-4455-8ccf-0b79321ec8a9

import Mathlib
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Theorems.hex_c6.hex_46.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_mulIsogeny_val
import Theorems.hex_63.hex_50.Thm_GroundTheory_Arith_Abelian_Isogeny_mulIsogeny_comp_val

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
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') (n : ℤ) (hn : n ≠ 0) :
    φ.comp (mulIsogeny E n hn) = (mulIsogeny E' n hn).comp φ :=
  Subtype.ext (by rw [comp_mulIsogeny_val, mulIsogeny_comp_val])
end GroundTheory.Arith.Abelian.Isogeny
