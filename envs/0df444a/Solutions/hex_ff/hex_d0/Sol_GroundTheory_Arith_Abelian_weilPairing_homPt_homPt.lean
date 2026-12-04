-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.weilPairing_homPt_homPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:47.139154+00:00
-- url     : https://prove2.me/submissions/17ddabef-12f7-4e4b-8423-4ac42d98d657

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
import Theorems.hex_54.hex_96.Thm_GroundTheory_Arith_Abelian_TateCharpoly_homPt_zsmul_homId
import Theorems.hex_c1.hex_a2.Thm_GroundTheory_Arith_Abelian_TateCharpoly_homDeg_nonneg
import Theorems.hex_43.hex_78.Thm_GroundTheory_Arith_Abelian_weilPairing_nsmul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
variable {ℓ}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} (hn : (n : F) ≠ 0) (a : isogEnd E) {P Q : E.toAffine.Point}
    (hP : n • P = 0) (hQ : n • Q = 0) :
    weilPairing E n (homPt a P) (homPt a Q) = weilPairing E n P Q ^ (homDeg a).toNat := by
  have hQ' : n • homPt a Q = 0 := by rw [← map_nsmul, hQ, map_zero]
  rw [← weilPairing_homDualFun a hn hP hQ']
  have e : homPt (homDualFun a) (homPt a Q) = (homDeg a).toNat • Q := by
    have h1 : homPt (homDualFun a) (homPt a Q) = homPt (homComp (homDual a) a) Q := by
      rw [homPt_homComp]; rfl
    rw [h1, homComp_homDual_self, homPt_zsmul_homId, ← natCast_zsmul,
      Int.toNat_of_nonneg (homDeg_nonneg a)]
  rw [e, weilPairing_nsmul_right hn hP hQ]
end GroundTheory.Arith.Abelian
