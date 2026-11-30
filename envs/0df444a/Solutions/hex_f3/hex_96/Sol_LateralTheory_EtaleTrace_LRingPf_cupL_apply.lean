-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.cupL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:28:15.42107+00:00
-- url     : https://prove2.me/submissions/27f3a1cf-d068-434d-bf8f-30f767a062ca

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf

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
variable (l : ℕ) [Fact l.Prime]
variable (E : Spc) {n m r : ℤ} (h : n + m = r)
namespace LateralTheory.EtaleTrace.LRingPf
theorem _root_.solution (hB : A11) (x : Hl l E n 0) (y : Hl l E m 0) (j : ℕ) :
    (cupL l E h hB x y).1 j = Ht.cast h (add_zero 0) (cup (l ^ j) (show Ht (l ^ j) E n 0 from x.1 j)
      (show Ht (l ^ j) E m 0 from y.1 j)) := rfl
end LateralTheory.EtaleTrace.LRingPf
