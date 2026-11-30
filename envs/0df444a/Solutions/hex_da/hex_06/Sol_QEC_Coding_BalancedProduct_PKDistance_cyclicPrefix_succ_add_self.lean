-- Prove2me | solution 1 for QEC.Coding.BalancedProduct.PKDistance.cyclicPrefix_succ_add_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T07:13:08.545612+00:00
-- url     : https://prove2.me/submissions/f12e6e8a-810a-40a6-ad9c-fff888e808ea

import Definitions.hex_79.hex_60.Def_QEC_Coding_BalancedProduct_HorizontalSubsystem
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
import Definitions.hex_48.hex_79.Def_QEC_Coding_BalancedProduct_TannerExpansion
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
import Theorems.hex_fb.hex_24.Thm_QEC_Coding_BalancedProduct_PKDistance_binaryWord_add_self
import Theorems.hex_42.hex_d7.Thm_QEC_Coding_BalancedProduct_PKDistance_cyclicPrefix_succ

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.PKDistance
open QEC.Coding
universe u v w
namespace QEC.Coding.BalancedProduct.PKDistance
theorem _root_.solution
    {I : Type u} {G : Type v} [Group G]
    (x : G) (t : Nat) (z : Word (ZMod 2) (I × G)) :
    cyclicPrefix x (t + 1) z + cyclicPrefix x t z =
      cyclicShift (x ^ t) z := by
  rw [cyclicPrefix_succ, add_assoc,
    add_comm (cyclicShift (x ^ t) z) (cyclicPrefix x t z),
    ← add_assoc, binaryWord_add_self, zero_add]
end QEC.Coding.BalancedProduct.PKDistance
