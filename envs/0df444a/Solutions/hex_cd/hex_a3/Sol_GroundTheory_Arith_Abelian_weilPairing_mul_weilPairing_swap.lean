-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.weilPairing_mul_weilPairing_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:50:14.509184+00:00
-- url     : https://prove2.me/submissions/138393bc-12d2-4915-9ef3-8e1553b5276d

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Theorems.hex_9c.hex_0c.Thm_GroundTheory_Arith_Abelian_weilPairing_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine AddSubgroup
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
variable {W}
variable (W)
variable {W}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} (hn : (n : F) ≠ 0) {S T : W.toAffine.Point}
    (hS : n • S = 0) (hT : n • T = 0) : weilPairing W n S T * weilPairing W n T S = 1 := by
  have hST : n • (S + T) = 0 := by rw [nsmul_add, hS, hT, add_zero]
  have h := weilPairing_self hn hST
  rw [weilPairing_add_left hn hS hT hST, weilPairing_add_right hn hS hS hT,
    weilPairing_add_right hn hT hS hT, weilPairing_self hn hS, weilPairing_self hn hT] at h
  rw [← h]
  ring
end GroundTheory.Arith.Abelian
