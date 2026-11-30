-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.assoc_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:21.665153+00:00
-- url     : https://prove2.me/submissions/965ae721-0d7b-48a9-b248-27c6abc9e52a

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Theorems.hex_10.hex_72.Thm_LateralTheory_EtaleTrace_LRingPf_cast_cast
import Theorems.hex_e0.hex_63.Thm_LateralTheory_EtaleTrace_LRingPf_cup_cast_left
import Theorems.hex_8a.hex_40.Thm_LateralTheory_EtaleTrace_LRingPf_cup_cast_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable {q : ℕ} {E E' : Spc} {n m r : ℤ} (h : n + m = r)
namespace LateralTheory.EtaleTrace.LRingPf
theorem _root_.solution (h6 : DivisorRingCompatibility) [NeZero q] {k s t w : ℤ} (h1 : n + m = s) (h2 : s + k = w) (h3 : m + k = t) (h4 : n + t = w)
    (a : Ht q E n 0) (b : Ht q E m 0) (c : Ht q E k 0) :
    Ht.cast h2 (add_zero 0) (cup q (Ht.cast h1 (add_zero 0) (cup q a b)) c) =
      Ht.cast h4 (add_zero 0) (cup q a (Ht.cast h3 (add_zero 0) (cup q b c))) := by
  rw [cup_cast_left, cup_cast_right, cast_cast, cast_cast, (h6 q E).2.1 a b c, cast_cast]
end LateralTheory.EtaleTrace.LRingPf
