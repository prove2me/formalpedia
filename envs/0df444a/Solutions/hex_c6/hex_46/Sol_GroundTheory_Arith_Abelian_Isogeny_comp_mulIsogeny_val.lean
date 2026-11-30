-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.comp_mulIsogeny_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:59:33.069487+00:00
-- url     : https://prove2.me/submissions/e786c416-e38b-4492-be90-9085427f0065

import Mathlib
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Theorems.hex_06.hex_ce.Thm_GroundTheory_Arith_Abelian_Isogeny_homComp_toHom
import Theorems.hex_91.hex_da.Thm_GroundTheory_Arith_Abelian_Isogeny_mulIsogeny_val
import Theorems.hex_3d.hex_63.Thm_GroundTheory_Arith_Abelian_Isogeny_toHom_val
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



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
    (φ.comp (mulIsogeny E n hn)).1 = n • φ.1 := by
  have h1 : (mulIsogeny E n hn).toHom = n • (homId : isogEnd E) :=
    Subtype.ext (by rw [toHom_val, mulIsogeny_val]; rfl)
  have := congrArg Subtype.val (homComp_toHom φ (mulIsogeny E n hn))
  rw [← toHom_val, ← this, h1]
  have e := map_zsmul (AddMonoidHom.mk' (homComp φ.toHom) (homComp_add_right φ.toHom)) n homId
  simp only [AddMonoidHom.mk'_apply] at e
  rw [e, homComp_id_right]
  rfl
end GroundTheory.Arith.Abelian.Isogeny
